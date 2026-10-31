"""Place recognition with a pre-trained network (DINOv2, PyTorch): which spot
of a recorded route a view shows - robust to camera angle, zoom, lighting and
people walking past, unlike exact point matching (l2_visual.PointRoute).

Each picture becomes a "fingerprint" (a vector); similar places have similar
fingerprints. The route's fingerprints are worked out once and kept in
<recording>\\place_index.npz.
"""
import json
import os

import numpy as np
from PIL import Image

import l2_visual as V

MODEL = "facebook/dinov2-small"
SIZE = (322, 196)  # network input (multiples of its 14 px patches), same shape as V.VIEW
TURN_ROWS = 7  # patch rows (of 14) measured for turning: the upper half
NEAR_ROWS = (7, 12)  # the nearby scene just ahead of the character
SURE = 0.08  #best match must beat the best match elsewhere on the route by this much


class PlaceModel:
    def __init__(self):
        import torch
        from transformers import Dinov2Model
        self.torch = torch
        self.device = "cuda" if torch.cuda.is_available() else "cpu"
        self.dtype = torch.float16 if self.device == "cuda" else torch.float32
        try:  # the copy already downloaded, without asking the internet
            self.net = Dinov2Model.from_pretrained(MODEL, use_safetensors=True, local_files_only=True)
        except OSError:
            self.net = Dinov2Model.from_pretrained(MODEL, use_safetensors=True)
        self.net = self.net.to(self.device, self.dtype).eval()
        self.mean = torch.tensor([0.485, 0.456, 0.406], device=self.device).view(1, 3, 1, 1)
        self.std = torch.tensor([0.229, 0.224, 0.225], device=self.device).view(1, 3, 1, 1)

    @staticmethod
    def prepare(image):
        """The game-world part of a full game picture (no interface panels),
        with the character's own name tag greyed out, as network input."""
        if image.size != (960, 540):
            image = image.resize((960, 540))
        a = np.asarray(image.convert("RGB").crop(V.VIEW), dtype=np.uint8).copy()
        x, y, w, h = V.NAME_TAG
        x, y = x - V.VIEW[0], y - V.VIEW[1]
        a[max(0, y):y + h, max(0, x):x + w] = 128
        return np.asarray(Image.fromarray(a).resize(SIZE, Image.BILINEAR), dtype=np.float32) / 255

    def tokens(self, images):
        """The network's output for full game pictures: n x (1 + patches) x 384."""
        torch = self.torch
        a = np.stack([self.prepare(im) for im in images])
        x = torch.from_numpy(a).to(self.device).permute(0, 3, 1, 2)
        x = ((x - self.mean) / self.std).to(self.dtype)
        with torch.no_grad():
            return self.net(pixel_values=x).last_hidden_state.float()

    def columns(self, image, rows=None):
        """What each column of the view shows (23 x 384, unit length):
        the scene's parts, left to right, over the given patch rows."""
        torch = self.torch
        grid = self.tokens([image])[0, 1:].view(SIZE[1] // 14, SIZE[0] // 14, -1)
        # Default: upper half only - the far scenery slides sideways when the
        # camera turns; the floor round the character swirls instead.
        top, bottom = rows or (0, TURN_ROWS)
        return torch.nn.functional.normalize(grid[top:bottom].mean(dim=0), dim=1)

    def turn(self, image_now, image_route, max_cols=7, rows=None):
        """How far the scene in image_now sits left/right of image_route, in
        view pixels (positive: further right = turn right to line up), and how
        sure (how much better the best shift is than no shift / the rest).
        rows=NEAR_ROWS: the nearby scene (posts, edges just ahead) instead."""
        a, b = self.columns(image_now, rows), self.columns(image_route, rows)
        n = a.shape[0]
        scores = []
        for s in range(-max_cols, max_cols + 1):
            x, y = (a[s:], b[:n - s]) if s >= 0 else (a[:n + s], b[-s:])
            scores.append(float((x * y).sum(dim=1).mean()))
        scores = np.array(scores)
        k = int(np.argmax(scores))
        sub = 0.0
        if 0 < k < len(scores) - 1:  # finer than one column
            l, c, r = scores[k - 1], scores[k], scores[k + 1]
            d = l - 2 * c + r
            sub = 0.5 * (l - r) / d if d < 0 else 0.0
        col_px = (V.VIEW[2] - V.VIEW[0]) / (SIZE[0] // 14)  # view pixels per column
        sure = float(scores[k] - np.median(scores))
        return (k - max_cols + sub) * col_px, sure

    def fingerprints(self, images, batch=32):
        """Unit-length fingerprints (n x 768) of full game pictures."""
        torch = self.torch
        out = []
        for i in range(0, len(images), batch):
            tokens = self.tokens(images[i:i + batch])
            cls = torch.nn.functional.normalize(tokens[:, 0], dim=1)
            # GeM pooling of the patch tokens: the scene's parts, wherever they are.
            patches = tokens[:, 1:].clamp(min=1e-6).pow(3).mean(dim=1).pow(1 / 3)
            gem = torch.nn.functional.normalize(patches, dim=1)
            out.append(torch.nn.functional.normalize(torch.cat([cls, gem], 1), dim=1).cpu().numpy())
        return np.concatenate(out) if out else np.zeros((0, 768), np.float32)


class PlaceRoute:
    """A recorded route as fingerprints, one about every `every` pictures."""

    def __init__(self, folder, model=None, every=4):
        self.model = model or PlaceModel()
        events = [json.loads(line) for line in open(os.path.join(folder, "events.jsonl"))]
        frames = [e for e in events if e["type"] == "frame"][::every]
        self.times = np.array([f["t"] for f in frames])
        self.files = [os.path.join(folder, "frames", f"{f['n']:05d}.jpg") for f in frames]
        cache = os.path.join(folder, "place_index.npz")
        self.prints = None
        if os.path.exists(cache):
            saved = np.load(cache)
            if saved["times"].shape == self.times.shape and np.allclose(saved["times"], self.times):
                self.prints = saved["prints"]
        if self.prints is None:
            self.prints = self.model.fingerprints([Image.open(p) for p in self.files])
            np.savez(cache, times=self.times, prints=self.prints)
        # The feedback loop: pictures earlier runs were sure of, labelled with
        # their route time - more views of each spot.
        self.experiences = 0
        root = os.path.join(folder, "experiences")
        for run in sorted(os.listdir(root)) if os.path.isdir(root) else []:
            index = os.path.join(root, run, "index.json")
            if not os.path.exists(index):
                continue
            items = json.load(open(index))
            files = [os.path.join(root, run, x["file"]) for x in items]
            self.prints = np.concatenate([self.prints, self.model.fingerprints(
                [Image.open(p) for p in files])])
            self.times = np.append(self.times, [x["t"] for x in items])
            self.files += files
            self.experiences += 1
        order = np.argsort(self.times, kind="stable")
        self.times, self.prints = self.times[order], self.prints[order]
        self.files = [self.files[i] for i in order]

    def locate(self, image, t=None, back=3.0, ahead=6.0):
        """(route seconds, similarity, sure) of a full game picture. With t:
        search only from `back` s behind to `ahead` s past it."""
        sims = self.prints @ self.model.fingerprints([image])[0]
        if t is not None:
            near = (self.times >= t - back) & (self.times <= t + ahead)
            if near.any():
                sims = np.where(near, sims, -1.0)
        i = int(np.argmax(sims))
        # How clearly it stands out from the rest of the route (other places).
        far = np.abs(self.times - self.times[i]) > 4.0
        margin = sims[i] - (sims[far & (sims > -1)].max() if (far & (sims > -1)).any() else 0.0)
        return float(self.times[i]), float(sims[i]), float(margin)
