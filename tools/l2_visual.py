"""Recognise where along a recorded route the character is, from what it
sees ("match with the surroundings"), and how far it's turned off course.

A route is a recording (l2_recorder.py) of walking it. Each picture is
reduced to a small grey "signature" of the game world (the interface panels
are left out). For a new view:
  - where:  the route picture whose signature matches best;
  - turned: how far the view is shifted left/right against that picture
            (positive = the view must turn right to line up).
"""
import json
import os
import time

import numpy as np
from PIL import Image

# The part of a 960x540 picture that shows the game world (no chat, skill bar,
# status, minimap or side buttons).
VIEW = (210, 40, 760, 380)  # left, top, right, bottom
MIN_POINTS = 15  # fewer agreeing points than this: not sure where we are
NAME_TAG = (440, 195, 90, 50)  # x, y, w, h (960x540): the character's name tag and icon
SIG = (48, 20)  # signature size: where-matching
STRIP = (220, 30)  # strip size: left/right shift measuring
MAX_SHIFT = 70  # strip pixels (~ a third of the view)


def view_image(im):
    if im.size != (960, 540):
        im = im.resize((960, 540))
    return im.convert("L").crop(VIEW)


def signature(view):
    a = np.asarray(view.resize(SIG, Image.BILINEAR), dtype=np.float32)
    a = a - a.mean()
    return (a / (np.linalg.norm(a) + 1e-6)).ravel()


def strip(view):
    """Edges (left/right brightness changes) of a band of the view: what
    lines up when the camera turns."""
    a = np.asarray(view.resize(STRIP, Image.BILINEAR), dtype=np.float32)
    gx = np.abs(np.diff(a, axis=1))  # vertical edges: crystal walls, pillars, gates
    col = gx.mean(axis=0)
    return (col - col.mean()) / (col.std() + 1e-6)


def shift_between(cur, ref):
    """How many strip pixels `cur` is shifted against `ref` (positive: the
    scene in cur sits further right = turn right to line up), and how sure."""
    best, best_s = -1e9, 0
    n = len(cur)
    for s in range(-MAX_SHIFT, MAX_SHIFT + 1):
        a = cur[max(0, s):n + min(0, s)]
        b = ref[max(0, -s):n - max(0, s)]
        if len(a) < n // 2:
            continue
        score = float(np.dot(a, b)) / len(a)
        if score > best:
            best, best_s = score, s
    return best_s, best


WIDE = (64, 16)  # turn-tolerant signature size
WIDE_SHIFT = 20  # columns tried each way (about a third of the view)


def wide(view):
    """A small grey picture of the view, compared at several left/right
    shifts so a different camera angle still matches."""
    a = np.asarray(view.resize(WIDE, Image.BILINEAR), dtype=np.float32)
    return a - a.mean()


def wide_scores(cur, refs):
    """For each reference (array n x H x W): the best match over left/right
    shifts, and that shift (positive: turn right to line up)."""
    n, h, w = refs.shape
    best = np.full(n, -1.0, dtype=np.float32)
    best_s = np.zeros(n, dtype=np.int32)
    for s in range(-WIDE_SHIFT, WIDE_SHIFT + 1):
        if s >= 0:
            a, b = cur[:, s:], refs[:, :, :w - s]
        else:
            a, b = cur[:, :w + s], refs[:, :, -s:]
        a = a - a.mean()
        b = b - b.mean(axis=(1, 2), keepdims=True)
        num = (b * a).sum(axis=(1, 2))
        den = np.sqrt((a * a).sum() * (b * b).sum(axis=(1, 2))) + 1e-6
        sc = num / den
        better = sc > best
        best[better], best_s[better] = sc[better], s
    return best, best_s


BACKGROUND = (40, 160)  # top, bottom (960x540): the far background band


def background_shift(view_now, view_before):
    """How far the far background moved left/right between two views (view
    pixels; negative = moved left), by phase correlation of its edges - a
    clean measure of a camera turn. Returns (shift, how sure 0..1)."""
    import cv2
    top, bottom = BACKGROUND[0] - VIEW[1], BACKGROUND[1] - VIEW[1]

    def edges(v):
        a = np.asarray(v, dtype=np.float32)[top:bottom]
        return cv2.Sobel(a, cv2.CV_32F, 1, 0, ksize=3)

    a, b = edges(view_before), edges(view_now)
    win = cv2.createHanningWindow(a.shape[::-1], cv2.CV_32F)
    (dx, _dy), sure = cv2.phaseCorrelate(a, b, win)
    return float(dx), float(sure)


class PointRoute:
    """The route as distinctive points (OpenCV ORB) - like robots and
    self-driving cars recognise places: crystal tips, pillar and gate edges
    are matched between two views, and only matches that agree on one
    left/right shift count (moving monsters and name tags don't agree)."""

    def __init__(self, folder, every=4, features=600):
        import cv2
        self.cv2 = cv2
        self.orb = cv2.ORB_create(nfeatures=features, fastThreshold=10)
        self.matcher = cv2.BFMatcher(cv2.NORM_HAMMING)
        events = [json.loads(line) for line in open(os.path.join(folder, "events.jsonl"))]
        frames = [e for e in events if e["type"] == "frame"][::every]
        self.times = np.array([f["t"] for f in frames])
        self.files = [os.path.join(folder, "frames", f"{f['n']:05d}.jpg") for f in frames]
        self.points = [self.describe(view_image(Image.open(p))) for p in self.files]

    def view(self, i):
        """The game-world view of route picture i."""
        return view_image(Image.open(self.files[i]))

    def describe(self, view):
        a = np.asarray(view).copy()
        # The character's own name tag and icon are always in the middle of
        # the screen: they'd "match" every picture, so leave them out.
        x0, y0 = NAME_TAG[0] - VIEW[0], NAME_TAG[1] - VIEW[1]
        a[max(0, y0):y0 + NAME_TAG[3], max(0, x0):x0 + NAME_TAG[2]] = 0
        keypoints, desc = self.orb.detectAndCompute(a, None)
        xy = np.array([k.pt for k in keypoints], dtype=np.float32) if keypoints else np.zeros((0, 2))
        return xy, desc

    def compare(self, cur, ref):
        """(agreeing matches, left/right shift in view pixels: positive = the
        scene sits further right now = turn right to line up)."""
        (xy1, d1), (xy2, d2) = cur, ref
        if d1 is None or d2 is None or len(d1) < 8 or len(d2) < 8:
            return 0, 0.0
        good = [m for m, n in (p for p in self.matcher.knnMatch(d1, d2, k=2) if len(p) == 2)
                if m.distance < 0.8 * n.distance]
        if len(good) < 6:
            return 0, 0.0
        dx = np.array([xy1[m.queryIdx][0] - xy2[m.trainIdx][0] for m in good])
        dy = np.array([xy1[m.queryIdx][1] - xy2[m.trainIdx][1] for m in good])
        # The shift most matches agree on (turning moves everything sideways
        # about equally; small up/down differences are allowed).
        best, best_dx = 0, 0.0
        for c in np.unique(np.round(dx / 10) * 10):
            agree = (np.abs(dx - c) < 15) & (np.abs(dy - np.median(dy)) < 25)
            if agree.sum() > best:
                best, best_dx = int(agree.sum()), float(np.median(dx[agree]))
        return best, best_dx

    def track(self, view, pos, back=8, ahead=12):
        """Where along the route (index), how many points agree, and the turn.
        ahead: route pictures it may move forward per check (about 5 a second)."""
        cur = self.describe(view)
        # While lost, look further ahead each check: we kept walking meanwhile.
        lost = getattr(self, "lost", 0)
        lo = max(0, pos - back)
        hi = min(len(self.times), pos + ahead * (1 + lost))
        results = [(self.compare(cur, self.points[i]), i) for i in range(lo, hi)]
        # Most agreeing points wins; on a tie the later picture (we move forwards).
        (count, shift), i = max(results, key=lambda r: (r[0][0], r[1]))
        if count < MIN_POINTS:  # not sure where we are: stay put rather than guess
            self.lost = lost + 1
            here = next(((c, s) for (c, s), j in results if j == pos), (count, 0.0))
            return pos, here[0], here[1]
        self.lost = 0
        return i, count, shift


class RouteMemory(PointRoute):
    """A route that learns: the recorded walk plus every "experience" saved
    by earlier runs (pictures labelled with where along the route they were
    taken). All are matched by route time, so more runs = more ways each
    spot has been seen (other monsters, angles, light) = better recognition.

    Experiences live in <recording>\\experiences\\<run>\\ as NNNNN.jpg plus
    index.json [{"file", "t"}]; only confident pictures are saved there.
    """

    def __init__(self, folder, every=4, features=600):
        super().__init__(folder, every, features)
        self.folder = folder
        self.sources = ["recording"] * len(self.times)
        exp_root = os.path.join(folder, "experiences")
        if os.path.isdir(exp_root):
            for run in sorted(os.listdir(exp_root)):
                index = os.path.join(exp_root, run, "index.json")
                if not os.path.exists(index):
                    continue
                for item in json.load(open(index)):
                    path = os.path.join(exp_root, run, item["file"])
                    self.files.append(path)
                    self.points.append(self.describe(view_image(Image.open(path))))
                    self.times = np.append(self.times, item["t"])
                    self.sources.append(run)
        order = np.argsort(self.times, kind="stable")
        self.times = self.times[order]
        self.files = [self.files[i] for i in order]
        self.points = [self.points[i] for i in order]
        self.sources = [self.sources[i] for i in order]
        self.experiences = len(set(self.sources)) - 1

    def locate(self, view, t, back=1.6, ahead=2.4):
        """Where along the route (seconds), how many points agree and the
        turn, searching from `back` s behind to `ahead` s past route time t
        (further ahead while lost). Unsure: stays at t."""
        cur = self.describe(view)
        lost = getattr(self, "lost", 0)
        lo = int(np.searchsorted(self.times, t - back))
        hi = int(np.searchsorted(self.times, t + ahead * (1 + lost)))
        results = [(self.compare(cur, self.points[i]), i) for i in range(lo, max(hi, lo + 1))
                   if i < len(self.times)]
        if not results:
            return t, 0, 0.0
        (count, shift), i = max(results, key=lambda r: (r[0][0], self.times[r[1]]))
        if count < MIN_POINTS:
            self.lost = lost + 1
            return t, count, 0.0
        self.lost = 0
        return float(self.times[i]), count, shift

    def nearest(self, t):
        """Index of the route picture closest to route time t."""
        return int(np.clip(np.searchsorted(self.times, t), 0, len(self.times) - 1))


class Experience:
    """Saves what a run sees (the feedback loop): confident pictures with
    their route time go to experiences\\<run>\\ for future runs; a run that
    ends stuck or lost is kept apart (failed_runs\\) for review instead."""

    def __init__(self, recording, every_seconds=0.5):
        self.run = time.strftime("%Y-%m-%d_%H-%M-%S")
        self.folder = os.path.join(recording, "experiences", self.run)
        os.makedirs(self.folder, exist_ok=True)
        self.index, self.every, self.last = [], every_seconds, -1e9
        self.recording = recording

    def add(self, image, route_t, points):
        """image: the full 960x540 PIL picture; saved if we were sure where we were."""
        now = time.monotonic()
        if points >= 2 * MIN_POINTS and now - self.last >= self.every:
            self.last = now
            name = f"{len(self.index):05d}.jpg"
            image.save(os.path.join(self.folder, name), quality=80)
            self.index.append({"file": name, "t": round(float(route_t), 2), "points": int(points)})

    def finish(self, succeeded, good_until=None):
        """Keep what was learned. A failed run still teaches what it saw
        before route time good_until (when it first lost the route - tracked
        reliably until then); the rest is kept apart in failed_runs\\."""
        if succeeded or good_until is None:
            good, bad = (self.index, []) if succeeded else ([], self.index)
        else:
            good = [x for x in self.index if x["t"] <= good_until - 2.0]
            bad = [x for x in self.index if x["t"] > good_until - 2.0]
        if bad:
            failed = os.path.join(self.recording, "failed_runs", self.run)
            os.makedirs(failed, exist_ok=True)
            for x in bad:
                os.replace(os.path.join(self.folder, x["file"]), os.path.join(failed, x["file"]))
            json.dump(bad, open(os.path.join(failed, "index.json"), "w"))
        if good:
            json.dump(good, open(os.path.join(self.folder, "index.json"), "w"))
        else:
            os.rmdir(self.folder)  # nothing learned: no empty experience
        return len(good)


class Route:
    """The pictures of a recorded walk, as signatures and strips."""

    def __init__(self, folder, every=4):
        events = [json.loads(line) for line in open(os.path.join(folder, "events.jsonl"))]
        frames = [e for e in events if e["type"] == "frame"][::every]
        self.times = np.array([f["t"] for f in frames])
        sigs, strips, wides = [], [], []
        for f in frames:
            view = view_image(Image.open(os.path.join(folder, "frames", f"{f['n']:05d}.jpg")))
            sigs.append(signature(view))
            strips.append(strip(view))
            wides.append(wide(view))
        self.sigs = np.stack(sigs)
        self.strips = strips
        self.wides = np.stack(wides)

    def track(self, view, pos, back=8, ahead=40):
        """Where along the route (index), how well it matches and the turn
        (wide columns, positive = turn right), searching from a little behind
        to a little ahead of pos."""
        lo, hi = max(0, pos - back), min(len(self.times), pos + ahead)
        scores, shifts = wide_scores(wide(view), self.wides[lo:hi])
        j = int(scores.argmax())
        return lo + j, float(scores[j]), int(shifts[j])

    def locate(self, view, near=None, window=None):
        """(index of the best-matching route picture, its score); near/window
        limit the search around an index we expect to be close."""
        scores = self.sigs @ signature(view)
        if near is not None and window:
            lo, hi = max(0, near - window), min(len(scores), near + window + 1)
            i = lo + int(np.argmax(scores[lo:hi]))
        else:
            i = int(np.argmax(scores))
        return i, float(scores[i])
