"""Seeing the way: a model that looks at the game picture and tells how far
it's free to walk in each direction ahead - the idea of comma.ai's openpilot
(a camera model that sees where the road goes), taught from our own walks.

1. Recording (DriveRecorder, used by the walker): while Auto Walk / Patrol
   walk, a small picture of the game every RECORD_EVERY seconds, with the
   camera's direction (the minimap's cone), every /loc reading and every
   block - Capture\\drive\\<time>\\ (frames\\*.jpg, log.jsonl).
2. Labels (label()): where each picture was taken (between the /loc readings
   before and after it) and which way the camera looked; from there, along
   RAYS directions round the camera's, how far the geodata (and the learned
   obstacles) leave free - up to RAY_MAX.
3. Training (train()): DINOv2 (frozen) describes the picture; a small head
   learns the free distances from it.
4. Seeing (FreeSpace.predict()): the free distances from a picture alone -
   no position needed, so it still sees a wall when /loc or the compass is off.

    py -3.14 l2_seeing.py label   [drive folder ...]   labels for recorded walks
    py -3.14 l2_seeing.py train                        train on all labelled walks
"""
import io
import json
import math
import os
import queue
import subprocess
import sys
import threading
import time

import numpy as np
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.abspath(sys.executable)) if getattr(sys, "frozen", False) \
    else os.path.dirname(HERE)
DRIVE_DIR = os.path.join(ROOT, "Capture", "drive")
MODEL_PATH = os.path.join(ROOT, "seeing_model.pt")

RECORD_EVERY = 0.5  # seconds between pictures while walking
RECORD_SIZE = (480, 270)  # the pictures are kept this small (the model looks at less still)
RAYS = tuple(range(-60, 61, 15))  # degrees off the camera's direction (+ = left, map angles)
RAY_MAX = 800  # world units: free further than this counts as "free"
RAY_STEP = 8  # world units between the points checked along a ray
LOC_GAP = 6.0  # seconds (Patrol reads /loc about every 4.6 s): a picture between two /loc readings at most this far apart gets a label


class DriveRecorder:
    """Keeps pictures and what the walker knew while it walked. Saving runs
    in a thread of its own, so the walker never waits for the disk."""

    def __init__(self, folder=None):
        self.folder = folder or os.path.join(DRIVE_DIR, time.strftime("%Y-%m-%d_%H-%M-%S"))
        os.makedirs(os.path.join(self.folder, "frames"), exist_ok=True)
        self.log = open(os.path.join(self.folder, "log.jsonl"), "a", encoding="utf-8", buffering=1)
        self.last = 0.0
        self.count = 0
        self.jobs = queue.Queue(maxsize=20)
        threading.Thread(target=self._save, name="drive-recorder", daemon=True).start()

    def _save(self):
        while True:
            image, path = self.jobs.get()
            try:
                image.save(path, quality=85)
            except OSError:
                pass

    def event(self, **fields):
        """A line in the log: {"t": monotonic seconds, ...}."""
        fields.setdefault("t", time.monotonic())
        try:
            self.log.write(json.dumps(fields) + "\n")
        except (OSError, ValueError):
            pass

    def frame(self, image, **fields):
        """A picture of the game (PIL, full window) now, if one is due."""
        now = time.monotonic()
        if now - self.last < RECORD_EVERY:
            return
        self.last = now
        name = f"{self.count:06d}.jpg"
        self.count += 1
        try:
            self.jobs.put_nowait((image.convert("RGB").resize(RECORD_SIZE, Image.BILINEAR),
                                  os.path.join(self.folder, "frames", name)))
        except queue.Full:
            return  # the disk is behind: skip this one
        self.event(t=now, frame=name, **fields)

    def close(self):
        try:
            self.log.close()
        except OSError:
            pass


# -- labels

def _free_along(geo, x, y, z, angle, reach=RAY_MAX, entry=True):
    """World units free from (x, y) at height z towards map angle (degrees),
    up to reach: until a wall between cells, a step too steep, or a learned
    obstacle. entry: a cell must be open on the side we come in by, too
    (else only the one we leave must be open that way - as the server
    checks a move: stricter on ledges' edges, where cells open one way only)."""
    import l2_geodata as G
    dx, dy = math.cos(math.radians(angle)), -math.sin(math.radians(angle))
    # From the ground's height where we stand (the layer nearest /loc's z):
    # /loc's z can be a few hundred off it (on slopes, between readings).
    try:
        reg = geo.region(x, y)
        prev_z, prev_n = reg.layer_at(*reg.cell_of(x, y), z)
    except Exception:
        return 0
    prev = (int(x // G.CELL), int(y // G.CELL))
    for d in range(RAY_STEP, reach + 1, RAY_STEP):
        px, py = x + dx * d, y + dy * d
        cell = (int(px // G.CELL), int(py // G.CELL))
        if cell == prev:
            continue
        try:
            reg = geo.region(px, py)
        except Exception:
            return d - RAY_STEP  # no geodata there
        h, n = reg.layer_at(*reg.cell_of(px, py), prev_z)
        # Out of the last cell and into this one: blocked only by a wall
        # between them (each cell says on which sides it's open), not by
        # one on another side (corridors: most cells have a wall somewhere).
        sx, sy = cell[0] - prev[0], cell[1] - prev[1]
        ok = True
        if sx:
            ok &= bool(prev_n & (G.EAST if sx > 0 else G.WEST)) and (not entry or bool(n & (G.WEST if sx > 0 else G.EAST)))
        if sy:  # (y grows to the south)
            ok &= bool(prev_n & (G.SOUTH if sy > 0 else G.NORTH)) and (not entry or bool(n & (G.NORTH if sy > 0 else G.SOUTH)))
        if not ok or abs(h - prev_z) > G.MAX_STEP:
            return d - RAY_STEP
        learned = geo.learned.get(cell)
        if learned is not None and abs(learned - h) < 200:
            return d - RAY_STEP
        prev, prev_z, prev_n = cell, h, n
    return reach


def label(folder, geo=None):
    """labels.jsonl in a recorded walk: per picture (with a /loc reading
    before and after it, close enough, and the camera's direction known)
    where it was taken and the free distance along each of RAYS."""
    sys.path.insert(0, HERE)
    if geo is None:
        sys.path.insert(0, ROOT)
        import l2_geonav as N
        geo = N.GeoMap()
    lines = [json.loads(s) for s in open(os.path.join(folder, "log.jsonl"), encoding="utf-8") if s.strip()]
    locs = [(e["t"], e["loc"]) for e in lines if "loc" in e and e["loc"][2] is not None]
    frames = [e for e in lines if "frame" in e]
    done = 0
    with open(os.path.join(folder, "labels.jsonl"), "w", encoding="utf-8") as out:
        j = 0
        for f in frames:
            if f.get("camera") is None:
                continue
            while j + 1 < len(locs) and locs[j + 1][0] <= f["t"]:
                j += 1
            if j + 1 >= len(locs) or locs[j][0] > f["t"]:
                continue
            (t0, a), (t1, b) = locs[j], locs[j + 1]
            if t1 - t0 > LOC_GAP:
                continue
            k = (f["t"] - t0) / max(1e-6, t1 - t0)
            x, y = a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k
            z = a[2] + (b[2] - a[2]) * k
            free = [_free_along(geo, x, y, z, f["camera"] + r) for r in RAYS]
            out.write(json.dumps({"frame": f["frame"], "x": round(x), "y": round(y), "z": round(z),
                                  "camera": f["camera"], "free": free}) + "\n")
            done += 1
    return done, len(frames)


# -- the model

# The part of a recorded (480 x 270) picture the model looks at: the game
# world between the top bar and the skill bars, without the chat on the left
# edge; resized for DINOv2 (multiples of its 14-pixel patches).
VIEW = (50, 20, 430, 200)
VIEW_SIZE = (378, 182)  # 27 x 13 patches
PATCH = 14


def _view(image):
    if image.size != RECORD_SIZE:
        image = image.resize(RECORD_SIZE, Image.BILINEAR)
    return image.convert("RGB").crop(VIEW).resize(VIEW_SIZE, Image.BILINEAR)


def _head(torch):
    """Patch descriptions (384 x 13 x 27) -> free share along each ray (0..1)."""
    nn = torch.nn
    return nn.Sequential(  # (dropout: few walks yet - it learns them by heart otherwise)
        nn.Dropout2d(0.2), nn.Conv2d(384, 64, 1), nn.ReLU(),
        nn.Conv2d(64, 32, 3, padding=1), nn.ReLU(),
        nn.AdaptiveAvgPool2d((3, len(RAYS))),  # rows: near / middle / far; columns: left to right
        nn.Flatten(), nn.Dropout(0.3), nn.Linear(32 * 3 * len(RAYS), len(RAYS)), nn.Sigmoid())


class _Features:
    """DINOv2 (frozen, the same small model the other tools use)."""

    def __init__(self):
        sys.path.insert(0, HERE)
        import l2_place as P
        self.m = P.PlaceModel()
        self.torch = self.m.torch

    def __call__(self, images):
        torch, m = self.torch, self.m
        a = np.stack([np.asarray(_view(im), dtype=np.float32) for im in images]) / 255
        x = torch.from_numpy(a).to(m.device).permute(0, 3, 1, 2)
        x = ((x - m.mean) / m.std).to(m.dtype)
        with torch.no_grad():
            tokens = m.net(pixel_values=x).last_hidden_state[:, 1:]
        rows, cols = VIEW_SIZE[1] // PATCH, VIEW_SIZE[0] // PATCH
        return tokens.view(len(images), rows, cols, -1).permute(0, 3, 1, 2).float()  # n x 384 x 13 x 27


BLOCKED_DIR = os.path.join(ROOT, "Capture", "blocked")


def train(folders=None, epochs=30, log=print):
    """Train the head on every labelled walk; the last walk (or every 5th
    picture with only one walk) is kept apart to check it. The pictures
    learned from are also learned mirrored (left and right swapped), and the
    walker's pictures of what blocked it (Capture\\blocked\\) as "nothing
    free straight ahead" (the other rays unknown). Saves MODEL_PATH."""
    from PIL import ImageOps
    feats = _Features()
    torch = feats.torch
    folders = folders or [os.path.join(DRIVE_DIR, d) for d in sorted(os.listdir(DRIVE_DIR))
                          if os.path.exists(os.path.join(DRIVE_DIR, d, "labels.jsonl"))]
    xs, ys, walk = [], [], []

    def add(images, labels, k):
        for i in range(0, len(images), 16):  # DINOv2 in batches
            xs.append(feats(images[i:i + 16]).half().cpu())
        ys.extend(labels)
        walk.extend([k] * len(labels))

    test_walk = len(folders) - 1 if len(folders) > 1 else None
    for k, fo in enumerate(folders):
        rows = [json.loads(s) for s in open(os.path.join(fo, "labels.jsonl"), encoding="utf-8") if s.strip()]
        images = [Image.open(os.path.join(fo, "frames", b["frame"])).convert("RGB") for b in rows]
        labels = [[f / RAY_MAX for f in b["free"]] for b in rows]
        add(images, labels, k)
        if k != test_walk:  # mirrored: RAYS run right to left, so the labels reversed
            add([ImageOps.mirror(im) for im in images], [lab[::-1] for lab in labels], -1)
        log(f"{os.path.basename(fo)}: {len(rows)} labelled pictures")
    if not ys:
        log("nothing to learn from yet - record some walks, then label them")
        return None
    blocked = sorted(os.path.join(BLOCKED_DIR, f) for f in os.listdir(BLOCKED_DIR)
                     if f.endswith(".png")) if os.path.isdir(BLOCKED_DIR) else []
    if blocked:
        ahead = [math.nan] * len(RAYS)
        ahead[len(RAYS) // 2] = 0.0
        add([Image.open(p).convert("RGB") for p in blocked], [ahead] * len(blocked), -1)
        log(f"pictures of being blocked: {len(blocked)}")
    x, y, walk = torch.cat(xs), torch.tensor(ys), torch.tensor(walk)
    test = walk == test_walk if test_walk is not None else (torch.arange(len(y)) % 5 == 0) & (walk == 0)
    dev = feats.m.device
    head = _head(torch).to(dev)
    opt = torch.optim.AdamW(head.parameters(), lr=3e-4, weight_decay=0.05)
    tr = torch.nonzero(~test).flatten()
    log(f"learning from {len(tr)} pictures (mirrored ones too), checking on {int(test.sum())}")
    for epoch in range(epochs):
        head.train()
        for idx in tr[torch.randperm(len(tr))].split(64):
            xb, yb = x[idx].to(dev).float(), y[idx].to(dev)
            known = ~torch.isnan(yb)
            loss = torch.nn.functional.smooth_l1_loss(head(xb)[known], yb[known], beta=0.1)
            opt.zero_grad()
            loss.backward()
            opt.step()
        if epoch % 3 == 2 or epoch == epochs - 1:
            log(f"round {epoch + 1}: " + check(head, x[test], y[test], dev, torch))
    torch.save({"head": head.state_dict(), "rays": RAYS, "ray_max": RAY_MAX,
                "view": VIEW, "view_size": VIEW_SIZE}, MODEL_PATH)
    log(f"saved {MODEL_PATH}")
    return head


def check(head, x, y, dev, torch):
    """How well the head does on pictures it didn't learn from."""
    head.eval()
    with torch.no_grad():
        p = torch.cat([head(xb.to(dev).float()).cpu() for xb in x.split(64)])
    err = (p - y).abs().mean().item() * RAY_MAX
    # straight ahead: is something within 250 units (seen / missed / false alarms)?
    mid = len(RAYS) // 2
    near, said = y[:, mid] * RAY_MAX < 250, p[:, mid] * RAY_MAX < 250
    return (f"off by {err:.0f} units on average ({len(y)} pictures); obstacles ahead within 250:"
            f" {int((near & said).sum())} seen, {int((near & ~said).sum())} missed,"
            f" {int((~near & said).sum())} false alarms")


class FreeSpace:
    """The trained model: free distance along each of RAYS from a picture."""

    def __init__(self, path=MODEL_PATH):
        self.feats = _Features()
        torch = self.feats.torch
        saved = torch.load(path, map_location=self.feats.m.device)
        self.rays, self.ray_max = saved["rays"], saved["ray_max"]
        self.head = _head(torch).to(self.feats.m.device)
        self.head.load_state_dict(saved["head"])
        self.head.eval()

    def predict(self, image):
        """{degrees off the camera: world units free} for a game picture (PIL)."""
        with self.feats.torch.no_grad():
            p = self.head(self.feats([image]))[0].cpu().numpy()
        return {r: float(v) * self.ray_max for r, v in zip(self.rays, p)}


def _sight_command():
    """How to start the model's process (L2 Helper.exe has no PyTorch: L2 Trainer.exe does)."""
    if getattr(sys, "frozen", False):
        return [os.path.join(ROOT, "L2 Trainer.exe"), "--serve"]
    return [sys.executable, os.path.join(HERE, "l2_train.py"), "--serve"]


class ModelSight:
    """The trained model for the walker, in a process of its own. look() never
    waits: of the pictures shown meanwhile the newest goes next; seen() is the
    newest answer. If it can't run, the note says so and seen() stays None."""

    def __init__(self, note=print):
        self.note = note
        self.proc = None
        self.answer = None  # ({ray: free units}, camera, when the picture was taken)
        self.picture = None
        self.lock = threading.Lock()
        self.new = threading.Event()
        try:
            self.proc = subprocess.Popen(_sight_command(), stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.DEVNULL, text=False,
                                         creationflags=subprocess.CREATE_NO_WINDOW)
        except OSError as e:
            note(f"the trained model can't run ({e}) - walking without it")
            return
        threading.Thread(target=self._work, daemon=True).start()

    def _work(self):
        try:
            if self.proc.stdout.readline().strip() != b"READY":
                raise OSError("it stopped while loading")
            self.note("the trained model is looking ahead")
            while True:
                self.new.wait()
                self.new.clear()
                with self.lock:
                    image, camera, t = self.picture
                data = io.BytesIO()
                image.convert("RGB").save(data, "JPEG", quality=90)
                self.proc.stdin.write(len(data.getvalue()).to_bytes(4, "little") + data.getvalue())
                self.proc.stdin.flush()
                free = json.loads(self.proc.stdout.readline())
                self.answer = (dict(zip(RAYS, free)), camera, t)
        except (OSError, ValueError) as e:
            self.answer = None
            self.note(f"the trained model stopped ({e}) - walking without it")

    def look(self, image, camera):
        with self.lock:
            self.picture = (image, camera, time.monotonic())
        self.new.set()

    def seen(self, fresh):
        """({ray: free units}, camera then), if from a picture at most fresh seconds old."""
        a = self.answer
        return a[:2] if a is not None and time.monotonic() - a[2] <= fresh else None

    def close(self):
        if self.proc is not None:
            self.note = lambda text: None
            try:
                self.proc.stdin.close()  # (it ends when its input does)
                self.proc.wait(5)
            except (OSError, subprocess.TimeoutExpired):
                self.proc.kill()


MANUAL_LOC_EVERY = 3.0  # seconds between /loc readings while you walk yourself
LOC_GIVE_UP = 3  # /loc failing this many times in a row: not typed any more (it doesn't work there)


def mm_heading(mm):
    return getattr(mm, "last_heading", None)
HANDS_KEYS = (0x01, 0x02, 0x04, 0x57, 0x41, 0x53, 0x44, 0x25, 0x26, 0x27, 0x28, 0x0D, 0x10, 0x11, 0x12)


def record_manual(name, stop_file, use_loc=True):
    """Record a walk you do yourself (not Patrol / Auto Walk): pictures and
    the camera's direction, and /loc every MANUAL_LOC_EVERY seconds - typed
    only while none of your keys or mouse buttons is held (W A S D, arrows,
    mouse buttons, Enter, Shift, Ctrl, Alt), so it never gets in your way.
    Ends when stop_file appears."""
    import ctypes
    import ctypes.wintypes
    sys.path.insert(0, ROOT)
    import random_clicker as r
    sys.modules.setdefault("random_clicker", r)
    import l2_geonav as N
    import l2_minimap as M
    user32 = ctypes.windll.user32
    r.load_character_names()
    game = r._window_of(name)
    if not game:
        print(f"no game window for {name}", flush=True)
        return
    rec = DriveRecorder(os.path.join(DRIVE_DIR, time.strftime("%Y-%m-%d_%H-%M-%S") + "_manual"))
    print(f"recording {name} into {rec.folder} - create {stop_file} to stop", flush=True)
    mm, engine = M.MiniMap(), r.create_ocr_engine()
    next_loc, locs, shown, failed = 0.0, 0, 0, (0 if use_loc else LOC_GIVE_UP)
    clicking = False
    while not os.path.exists(stop_file):
        time.sleep(0.1)
        if user32.GetForegroundWindow() != game:
            continue
        gx, gy, gw, gh = r.game_client_rect(game)
        # What you do: where you click (walking there - so it's walkable),
        # and the movement keys held. Kept as a share of the window.
        left = bool(user32.GetAsyncKeyState(0x01) & 0x8000)
        if left and not clicking:
            pt = ctypes.wintypes.POINT()
            user32.GetCursorPos(ctypes.byref(pt))
            if gx <= pt.x < gx + gw and gy <= pt.y < gy + gh:
                # The cursor's shape tells a click on the ground (walking
                # there) from one on something (a crystal, a monster, an NPC).
                class CURSORINFO(ctypes.Structure):
                    _fields_ = [("cbSize", ctypes.c_uint32), ("flags", ctypes.c_uint32),
                                ("hCursor", ctypes.c_void_p), ("pt", ctypes.wintypes.POINT)]
                ci = CURSORINFO()
                ci.cbSize = ctypes.sizeof(CURSORINFO)
                user32.GetCursorInfo(ctypes.byref(ci))
                rec.event(click=[round((pt.x - gx) / gw, 4), round((pt.y - gy) / gh, 4)],
                          camera=mm_heading(mm), cursor=ci.hCursor or 0)
        clicking = left
        w, h, b = r.capture_scaled(gx, gy, gw, gh, gw, gh)
        image = Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")
        x0, y0, x1, y1 = M.search_box(gw, gh)
        _, heading = mm.compass(np.asarray(image.crop((x0, y0, x1, y1))), x0, y0)
        mm.last_heading = heading
        if heading is not None:
            keys = "".join(k for k, vk in (("W", 0x57), ("A", 0x41), ("S", 0x53), ("D", 0x44))
                           if user32.GetAsyncKeyState(vk) & 0x8000)
            rec.frame(image, camera=heading, keys=keys)
        hands = any(user32.GetAsyncKeyState(k) & 0x8000 for k in HANDS_KEYS)
        # /loc - not where it doesn't answer (e.g. inside Replica): after
        # LOC_GIVE_UP failures in a row it's left alone.
        if failed < LOC_GIVE_UP and time.monotonic() >= next_loc and not hands and not r.overlay_input_open():
            next_loc = time.monotonic() + MANUAL_LOC_EVERY
            typed = time.monotonic()
            N.type_loc()
            time.sleep(0.7)
            found = N.read_loc_line(game, engine)
            if found:
                rec.event(t=typed, loc=list(found[:3]))
                locs, failed = locs + 1, 0
            else:
                failed += 1
                if failed == LOC_GIVE_UP:
                    print("/loc doesn't answer here - not typing it any more (pictures, compass and"
                          " your clicks are still recorded)", flush=True)
        if rec.count >= shown + 100:
            shown = rec.count
            print(f"{rec.count} pictures, {locs} /loc readings", flush=True)
    rec.close()
    print(f"stopped: {rec.count} pictures, {locs} /loc readings", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["record"]:
        record_manual(sys.argv[2], sys.argv[3], use_loc="noloc" not in sys.argv[4:])
    elif sys.argv[1:2] == ["label"]:
        folders = sys.argv[2:] or [os.path.join(DRIVE_DIR, d) for d in sorted(os.listdir(DRIVE_DIR))]
        for fo in folders:
            n, total = label(fo)
            print(f"{os.path.basename(fo)}: {n} of {total} pictures labelled")
    elif sys.argv[1:2] == ["train"]:
        train(sys.argv[2:] or None)
    else:
        print(__doc__)
