"""Read the Lineage II minimap: where the character is, which way the camera
looks, and how far the floor goes in every direction before a wall.

The minimap is north-up and centred on the character (the orange arrow); the
pale cone from the arrow is the camera's view. Corridors and rooms are drawn
light, walls and the void dark.

All coordinates here are in full game-window pixels.
"""
import math
import time

import numpy as np
from PIL import Image

SEARCH = (0.65, 0.0, 1.0, 0.45)  # where to look for the minimap (share of the window)
ARROW_SIZE = (60, 260)  # pixels in the arrow's (slightly widened) orange clump
RAY_STEP_DEG = 5
RAY_MAX = 150  # pixels: stay inside the minimap (it reaches ~170+ px round the arrow)
WALL_RUN = 3  # this many dark pixels in a row along a ray = a wall


def _orange(r, g, b):
    # The arrow is small, gold-orange (about 180,134,65), its tip paler.
    return ((r > 140) & (g > 80) & (g < 180) & (b < 110) & (r - b > 85)).astype(np.uint8)


def find_arrows(a, ox, oy):
    """Centres of the orange clumps in RGB array a (offset ox, oy) that could
    be the character arrow, the biggest first."""
    r, g, b = a[..., 0].astype(int), a[..., 1].astype(int), a[..., 2].astype(int)
    import cv2
    n, _, stats, centres = cv2.connectedComponentsWithStats(
        cv2.dilate(_orange(r, g, b), np.ones((5, 5), np.uint8)))
    # Its clump is ~100-200 pixels: not the big moon icon at the map's corner
    # (~400), not the small icons along the screen's right edge.
    found = sorted(((stats[i][4], centres[i]) for i in range(1, n)
                    if ARROW_SIZE[0] <= stats[i][4] <= ARROW_SIZE[1] and centres[i][0] < a.shape[1] - 50),
                   key=lambda f: -f[0])
    return [(float(cx) + ox, float(cy) + oy) for _, (cx, cy) in found]


def find_arrow(a, ox, oy):
    """Centre of the orange character arrow in RGB array a (offset ox, oy)."""
    found = find_arrows(a, ox, oy)
    return found[0] if found else None


CONE_ANGLE = (55, 115)  # degrees: the cone's opening (measured ~75-90)


def cone_heading(a, ax, ay, ox, oy, radius=45):
    """Map angle (degrees, 0 = east, 90 = north) the camera looks to, or None.

    The cone is a pale yellow light with straight edges; its tip sits at the
    arrow's side (not its centre) and it fades towards the far end, so: cut
    out its light (the arrow taken out), fit a triangle round it, and go from
    the corner nearest the arrow to the middle of the opposite side."""
    import cv2
    x0, y0 = max(0, int(ax - ox - radius)), max(0, int(ay - oy - radius))
    part = a[y0:int(ay - oy + radius), x0:int(ax - ox + radius)].astype(np.int32)
    if part.size == 0:
        return None
    r, g, b = part[..., 0], part[..., 1], part[..., 2]
    cx, cy = ax - ox - x0, ay - oy - y0  # the arrow in part
    # (yellow: green almost as strong as red - monsters' red dots are not;
    # warmer than the teal floor, the grey sky and the dark ground)
    light = (r - b >= 18) & (g >= 0.8 * r) & (r >= 45)
    light &= ~cv2.dilate(_orange(r, g, b), np.ones((3, 3), np.uint8)).astype(bool)
    yy, xx = np.mgrid[0:part.shape[0], 0:part.shape[1]]
    d = np.hypot(xx - cx, yy - cy)
    light &= d < radius
    n, lab, stats, _ = cv2.connectedComponentsWithStats(light.astype(np.uint8))
    # the biggest clump that comes within 12 px of the arrow
    best = max((i for i in range(1, n) if d[lab == i].min() < 12),
               key=lambda i: stats[i][4], default=0)
    if not best or stats[best][4] < 40:
        return None
    pts = np.argwhere(lab == best)[:, ::-1].astype(np.float32).reshape(-1, 1, 2)
    area, tri = cv2.minEnclosingTriangle(pts)
    tri = tri.reshape(3, 2)
    if stats[best][4] < 0.4 * area:  # not a cone-like (filled triangle) shape
        return None
    i = int(np.argmin(np.hypot(tri[:, 0] - cx, tri[:, 1] - cy)))
    tip, s1, s2 = tri[i], tri[(i + 1) % 3], tri[(i + 2) % 3]
    v1, v2 = s1 - tip, s2 - tip
    opening = math.degrees(math.acos(np.clip(np.dot(v1, v2) / (np.linalg.norm(v1) * np.linalg.norm(v2) + 1e-9),
                                             -1, 1)))
    if not CONE_ANGLE[0] <= opening <= CONE_ANGLE[1]:
        return None
    mx, my = (s1 + s2) / 2 - tip
    return math.degrees(math.atan2(-my, mx)) % 360


# The minimap's button row (the 5 buttons along its bottom, 116 x 25 grey): it
# finds the minimap wherever it is and however big it is.
BUTTONS_PNG = (
    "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"
    "AElFTkSuQmCC"
)
BUTTONS_MATCH = 0.7  # template match needed to trust where the button row is
TIP_GUESS = (33.5, -73)  # the cone's tip from the button row's top-left (a field-size minimap)
TIP_SEARCH = 14  # pixels round that guess where the tip is looked for (towns: a smaller minimap)
TIP_EVERY, TIP_KEEP = 8, 9  # the tip measured every 8th look (~1 s walking), the median of the last 9 used
CONE_HALF = 40  # degrees: half the cone's opening
CONE_RAYS = (7, 26)  # pixels from the tip along which the brightness is taken
CONE_CONTRAST = 15  # the cone's slice must be this much brighter than beside it
CONE_CANDIDATES, CONE_APART = 3, 30  # the best 3 headings (this many degrees apart) kept as the cone's
CONE_EXPECT = 50  # degrees: of those, the nearest this near the expected heading is taken


def _buttons():
    if not hasattr(_buttons, "t"):
        import base64
        import cv2
        _buttons.t = cv2.imdecode(np.frombuffer(base64.b64decode("".join(BUTTONS_PNG)), np.uint8),
                                  cv2.IMREAD_GRAYSCALE)
    return _buttons.t


def find_buttons(grey):
    """Top-left (x, y) of the minimap's button row in grey picture, or None."""
    import cv2
    t = _buttons()
    if grey.shape[0] < t.shape[0] or grey.shape[1] < t.shape[1]:
        return None
    _, score, _, at = cv2.minMaxLoc(cv2.matchTemplate(grey, t, cv2.TM_CCOEFF_NORMED))
    return at if score >= BUTTONS_MATCH else None


_DEGS = np.arange(360)
_RR = np.arange(CONE_RAYS[0], CONE_RAYS[1], 1.0)
_RAY_X = np.cos(np.radians(_DEGS))[:, None] * _RR[None, :]
_RAY_Y = -np.sin(np.radians(_DEGS))[:, None] * _RR[None, :]


def cone_scores(grey, cx, cy):
    """For each heading (degree), how much the CONE_HALF*2-degree slice that
    way from the cone's tip at (cx, cy) in grey picture is brighter than the
    directions beside it - the cone's is the highest (it lightens whatever
    the minimap shows under it - also a town's beige), mostly."""
    ys = np.clip(np.round(cy + _RAY_Y).astype(int), 0, grey.shape[0] - 1)
    xs = np.clip(np.round(cx + _RAY_X).astype(int), 0, grey.shape[1] - 1)
    prof = grey[ys, xs].astype(np.float32).mean(axis=1)
    c = np.r_[0.0, np.cumsum(np.r_[prof, prof, prof])]

    def mean(lo, hi):  # mean of the profile from lo to hi degrees round each direction
        return (c[360 + _DEGS + hi] - c[360 + _DEGS + lo]) / (hi - lo)

    side = 35
    score = mean(-CONE_HALF, CONE_HALF + 1) - (mean(-CONE_HALF - 5 - side, -CONE_HALF - 5)
                                               + mean(CONE_HALF + 6, CONE_HALF + 6 + side)) / 2
    return score


def cone_sweep(grey, cx, cy):
    """(heading, contrast): the best of cone_scores."""
    score = cone_scores(grey, cx, cy)
    k = int(np.argmax(score))
    return float(k), float(score[k])


def cone_candidates(score, n=CONE_CANDIDATES):
    """The n best (heading, contrast) of cone_scores, CONE_APART
    degrees apart at least, best first - the cone and what can look like it
    (a bright building's corner at the minimap's middle), contrast >= CONE_CONTRAST."""
    out = []
    for k in np.argsort(-score):
        if score[k] < CONE_CONTRAST:
            break
        if all(abs(angle_diff(float(k), h)) > CONE_APART for h, _ in out):
            out.append((float(k), float(score[k])))
            if len(out) == n:
                break
    return out


def edge_score(grey, cx, cy):
    """How sharp the cone's two edges are seen from (cx, cy): the brightness
    step across each edge, at three distances. Only from the true tip are the
    edges straight lines out of it (sharp at every distance)."""
    total = np.zeros(360)
    for r0, r1 in ((7, 13), (13, 19), (19, 26)):
        rr = np.arange(r0, r1, 1.0)
        ys = np.clip(np.round(cy - np.sin(np.radians(_DEGS))[:, None] * rr).astype(int), 0, grey.shape[0] - 1)
        xs = np.clip(np.round(cx + np.cos(np.radians(_DEGS))[:, None] * rr).astype(int), 0, grey.shape[1] - 1)
        p = grey[ys, xs].astype(np.float32).mean(axis=1)
        c = np.r_[0.0, np.cumsum(np.r_[p, p, p])]

        def mean(lo, hi):
            return (c[360 + _DEGS + hi] - c[360 + _DEGS + lo]) / (hi - lo)

        h = CONE_HALF
        total += mean(-h + 1, -h + 9) - mean(-h - 9, -h - 1) + mean(h - 8, h) - mean(h + 2, h + 10)
    return float(total.max())


def find_tip(a, grey, buttons):
    """The cone's tip (the minimap's middle): the character's orange arrow
    near TIP_GUESS from the button row (only the arrow's orange, not the gold
    of town icons), then the point within 3 px where the cone's edges are
    sharpest (not further: a town's drawn walls have sharp edges too)."""
    import cv2
    gx, gy = buttons[0] + TIP_GUESS[0], buttons[1] + TIP_GUESS[1]
    reach = TIP_SEARCH + 6
    x0, y0 = max(0, int(gx - reach)), max(0, int(gy - reach))
    p = a[y0:int(gy + reach), x0:int(gx + reach), :3].astype(int)
    r, g, b = p[..., 0], p[..., 1], p[..., 2]
    orange = ((r > 140) & (g > 70) & (g < 165) & (b < 110) & (r - b > 85) & (r - g > 25)).astype(np.uint8)
    # Each orange clump (the arrow's pieces joined up) - other orange icons
    # can be near too (a town's teleport swirl): the arrow is the one the
    # cone starts from, i.e. where the cone's edges are sharpest.
    n, _, stats, centres = cv2.connectedComponentsWithStats(cv2.dilate(orange, np.ones((5, 5), np.uint8)))
    spots = [(float(cx) + x0, float(cy) + y0) for i, (cx, cy) in enumerate(centres) if i and stats[i][4] >= 12]
    if spots:
        gx, gy = max(spots, key=lambda s: edge_score(grey, *s))
    best = max((edge_score(grey, gx + dx, gy + dy), gx + dx, gy + dy)
               for dx in range(-3, 4) for dy in range(-3, 4))
    return best[1], best[2]


def search_box(w, h):
    """Where to look for the minimap in a w x h game window (x0, y0, x1, y1)."""
    return int(SEARCH[0] * w), int(SEARCH[1] * h), int(SEARCH[2] * w), int(SEARCH[3] * h)


class MiniMap:
    def __init__(self):
        self.floor = None  # brightness of the floor the character stands on
        self.arrow = None  # where the arrow was last found (the old way)
        self.buttons = None  # top-left of the minimap's button row (in a), when found
        self.tip = None  # the cone's tip (in a): the minimap's middle
        self.tips, self.looks = [], 0  # recent measurements of the tip; looks since the minimap was found
        self.grey = None  # the last look's grey picture, when the minimap was found in it

    def compass(self, a, ox, oy, expect=None):
        """The cone's tip (x, y) - the character, the minimap's middle - and
        the camera's map angle (degrees) or None, from RGB array a of the
        window's part at (ox, oy). The minimap is found by its button row; the
        tip never moves while the minimap stays put, so it's searched for only
        when the minimap is new or has moved (it's smaller in towns).
        expect: where the cone should point (e.g. the last reading plus what
        we turned since) - of the likely headings, the one nearest that (a
        bright building's corner at the middle can outshine the cone, but it
        doesn't turn with the camera)."""
        import cv2
        grey = cv2.cvtColor(np.ascontiguousarray(a[..., :3]), cv2.COLOR_RGB2GRAY)
        self.grey = None
        found = None
        if self.buttons is not None:  # still where it was? (a quick look round there)
            bx, by = self.buttons
            x0, y0 = max(0, bx - 6), max(0, by - 6)
            near = find_buttons(grey[y0:by + 6 + _buttons().shape[0], x0:bx + 6 + _buttons().shape[1]])
            found = (near[0] + x0, near[1] + y0) if near else None
        if found is None:
            found = find_buttons(grey)
        if found is None:
            return self._compass_arrow(a, ox, oy)  # no button row: the old way
        if self.tip is None or self.buttons is None or max(abs(found[0] - self.buttons[0]),
                                                           abs(found[1] - self.buttons[1])) > 1:
            self.buttons, self.tips, self.looks = found, [], 0  # a new minimap (or moved)
        # The tip, measured afresh every TIP_EVERY looks: one measurement can
        # be off by a few pixels (it depends on where the cone points) - the
        # median of the last TIP_KEEP is steady.
        # (Every look until there are 3: one alone can be a town's gold icon.)
        if self.looks % TIP_EVERY == 0 or len(self.tips) < 3:
            self.tips = (self.tips + [find_tip(a, grey, found)])[-TIP_KEEP:]
            self.tip = (float(np.median([t[0] for t in self.tips])), float(np.median([t[1] for t in self.tips])))
        self.looks += 1
        self.grey = grey  # (for the Odometer: the minimap found, its middle known)
        tip = (self.tip[0] + ox, self.tip[1] + oy)
        likely = cone_candidates(cone_scores(grey, *self.tip))
        if not likely:
            return tip, None
        if expect is not None:
            near = [h for h, _ in likely if abs(angle_diff(h, expect)) <= CONE_EXPECT]
            if near:
                return tip, min(near, key=lambda h: abs(angle_diff(h, expect)))
        return tip, likely[0][0]

    def _compass_arrow(self, a, ox, oy):
        """The arrow (x, y) and the camera's map angle (degrees) or None, from
        RGB array a of the window's part at (ox, oy). The arrow is the orange
        clump with the camera's cone beside it (other orange icons have none)."""
        if self.arrow is not None:  # it stays put (the map is centred on it): look there first
            ax0, ay0 = int(self.arrow[0] - ox), int(self.arrow[1] - oy)
            x0, y0 = max(0, ax0 - 30), max(0, ay0 - 30)
            for arrow in find_arrows(a[y0:ay0 + 30, x0:ax0 + 30], ox + x0, oy + y0):
                heading = cone_heading(a, *arrow, ox, oy)
                if heading is not None:
                    return arrow, heading
        found = find_arrows(a, ox, oy)
        for arrow in found:
            heading = cone_heading(a, *arrow, ox, oy)
            if heading is not None:
                self.arrow = arrow
                return arrow, heading
        if self.arrow is None and found:
            return found[0], None
        return self.arrow, None

    def read(self, image):
        """image: full-size RGB PIL picture of the game window. Returns dict
        with arrow (x, y), heading (deg) and rays {angle: free pixels}, or None."""
        w, h = image.size
        box = search_box(w, h)
        a = np.asarray(image.crop(box).convert("RGB"))
        arrow, heading = self.compass(a, box[0], box[1])
        if arrow is None:
            return None
        grey = a.astype(np.float32).mean(axis=2)
        ax, ay = arrow[0] - box[0], arrow[1] - box[1]
        # The floor's brightness: a ring just round the arrow (beyond arrow and cone tip).
        yy, xx = np.mgrid[0:grey.shape[0], 0:grey.shape[1]]
        ring = (np.hypot(xx - ax, yy - ay) > 14) & (np.hypot(xx - ax, yy - ay) < 22)
        floor = float(np.median(grey[ring]))
        self.floor = floor if self.floor is None else 0.8 * self.floor + 0.2 * floor
        walk = grey >= self.floor * 0.78
        rays = {}
        for ang in range(0, 360, RAY_STEP_DEG):
            dx, dy = math.cos(math.radians(ang)), -math.sin(math.radians(ang))
            dark, dist = 0, 0
            for s in range(10, RAY_MAX):  # start past the arrow and cone
                x, y = int(round(ax + dx * s)), int(round(ay + dy * s))
                if not (0 <= x < walk.shape[1] and 0 <= y < walk.shape[0]):
                    break
                if walk[y, x]:
                    dark, dist = 0, s
                else:
                    dark += 1
                    if dark >= WALL_RUN:
                        break
            rays[ang] = dist
        return {"arrow": arrow, "heading": heading, "rays": rays, "box": box,
                "walk": walk, "floor": self.floor, "grey": grey}


def centreline(walk, arrow_xy, radius=RAY_MAX):
    """The middle of the corridors and rooms round the character: the ridge of
    the floor's distance-to-wall (points furthest from both walls), only on
    the floor connected to the character. Returns an (n, 2) array of x, y in
    the same pixels as walk, and the distance-to-wall there."""
    import cv2
    ax, ay = int(round(arrow_xy[0])), int(round(arrow_xy[1]))
    m = walk.astype(np.uint8)
    yy, xx = np.mgrid[0:m.shape[0], 0:m.shape[1]]
    m[np.hypot(xx - ax, yy - ay) > radius] = 0
    m[np.hypot(xx - ax, yy - ay) < 9] = 1  # under the arrow and cone: floor
    m = cv2.morphologyEx(m, cv2.MORPH_OPEN, np.ones((3, 3), np.uint8))
    m = cv2.morphologyEx(m, cv2.MORPH_CLOSE, np.ones((5, 5), np.uint8))
    _, labels = cv2.connectedComponents(m)
    own = labels[ay, ax] if 0 <= ay < m.shape[0] and 0 <= ax < m.shape[1] else 0
    if own == 0:
        return np.zeros((0, 2)), np.zeros(0)
    m = (labels == own).astype(np.uint8)
    dist = cv2.distanceTransform(m, cv2.DIST_L2, 5)
    ridge = (dist >= cv2.dilate(dist, np.ones((5, 5), np.uint8)) - 0.6) & (dist >= 4)
    ys, xs = np.nonzero(ridge)
    return np.stack([xs, ys], axis=1).astype(np.float32), dist[ys, xs]


def map_shift(grey_now, grey_before, centre, half=110):
    """How far the map moved between two readings (map pixels; the map moves
    opposite to the character), by phase correlation round the arrow with the
    arrow, cone and range circle area softened. Returns (dx, dy, sure)."""
    import cv2
    cx, cy = int(centre[0]), int(centre[1])

    def patch(g):
        p = g[cy - half:cy + half, cx - half:cx + half].astype(np.float32)
        if p.shape != (2 * half, 2 * half):
            return None
        yy, xx = np.mgrid[-half:half, -half:half]
        p = p.copy()
        p[np.hypot(xx, yy) < 28] = p.mean()  # the arrow and cone move with us
        return p

    a, b = patch(grey_now), patch(grey_before)
    if a is None or b is None:
        return 0.0, 0.0, 0.0
    win = cv2.createHanningWindow(a.shape[::-1], cv2.CV_32F)
    (dx, dy), sure = cv2.phaseCorrelate(b, a, win)
    return float(dx), float(dy), float(sure)


ODO_HALF = (88, 55)  # pixels round the middle compared (inside a town's minimap, clear of its title and buttons)
ODO_HIDE = (26, 36)  # pixels from the middle: the arrow and cone (turning with the camera) faded out over this
ODO_SURE = 0.15  # phase correlation's peak needed to trust a shift
ODO_REKEY = 20  # pixels moved from the picture compared against: take a new one
ODO_UNSURE = 5  # readings in a row not trusted: start again from a new picture
ODO_JUMP = (6, 20)  # pixels + pixels per second since the last trusted reading: further is a wrong match


class Odometer:
    """How far the character moved, from the minimap sliding under the arrow
    (the map is north up; the arrow stays in the middle). Each reading is
    compared with a key picture - taken afresh every ODO_REKEY pixels - so
    the small errors of each comparison don't add up reading by reading."""

    def __init__(self):
        self.key = None  # (patch, where on the minimap)
        self.base = np.zeros(2)  # the character's map pixels (east, south) when the key was taken
        self.total = np.zeros(2)  # ...and now
        self.epoch = 0  # +1 whenever the count starts again (totals of different epochs don't compare)
        self.unsure = 0
        self.sure = 0.0
        self.t = 0.0  # when the last trusted reading was
        self._weight = None

    def _patch(self, grey, centre):
        hx, hy = ODO_HALF
        cx, cy = centre
        p = grey[cy - hy:cy + hy, cx - hx:cx + hx].astype(np.float32)
        if p.shape != (2 * hy, 2 * hx):
            return None
        if self._weight is None:
            import cv2
            yy, xx = np.mgrid[-hy:hy, -hx:hx]
            fade = np.clip((np.hypot(xx, yy) - ODO_HIDE[0]) / (ODO_HIDE[1] - ODO_HIDE[0]), 0, 1)
            self._weight = (fade * cv2.createHanningWindow((2 * hx, 2 * hy), cv2.CV_32F)).astype(np.float32)
        return (p - p.mean()) * self._weight

    def update(self, grey, tip):
        """grey: the minimap's part of the window (as compass got it), tip:
        the minimap's middle in it. Returns the character's total map pixels
        moved (east, south), or None if this reading can't be trusted."""
        import cv2
        centre = (int(round(tip[0])), int(round(tip[1])))
        now = self._patch(grey, centre)
        if now is None:
            self.key = None
            return None
        if self.key is None or self.unsure >= ODO_UNSURE or max(abs(centre[0] - self.key[1][0]),
                                                               abs(centre[1] - self.key[1][1])) > 3:
            self.epoch += 1  # lost track (what moved meanwhile is unknown), or another minimap (scale)
        if self.key is None or self.key[1] != centre or self.unsure >= ODO_UNSURE:
            self.key, self.base, self.unsure, self.t = (now, centre), self.total.copy(), 0, time.monotonic()
            return self.total.copy()
        (dx, dy), self.sure = cv2.phaseCorrelate(self.key[0], now)
        t = time.monotonic()
        total = self.base - (dx, dy)  # the map slides the other way
        # Further than we can run since the last trusted reading: a wrong
        # match (the minimap redrawn, a window over it), not a move.
        if self.sure < ODO_SURE or math.hypot(*(total - self.total)) > ODO_JUMP[0] + ODO_JUMP[1] * (t - self.t):
            self.unsure += 1
            return None
        self.unsure, self.t = 0, t
        self.total = total
        if math.hypot(dx, dy) > ODO_REKEY:
            self.key, self.base = (now, centre), self.total.copy()
        return self.total.copy()


def angle_diff(a, b):
    """Signed smallest difference a - b in degrees (-180..180)."""
    return (a - b + 180) % 360 - 180


def draw(image, info, out):
    from PIL import ImageDraw
    box = info["box"]
    im = image.crop(box).convert("RGB")
    d = ImageDraw.Draw(im)
    ax, ay = info["arrow"][0] - box[0], info["arrow"][1] - box[1]
    for ang, dist in info["rays"].items():
        dx, dy = math.cos(math.radians(ang)), -math.sin(math.radians(ang))
        d.line([(ax, ay), (ax + dx * dist, ay + dy * dist)], fill=(255, 60, 60), width=1)
    pts, _ = centreline(info["walk"], (ax, ay))
    for x, y in pts:
        d.point((x, y), fill=(60, 255, 80))
    if info["heading"] is not None:
        hx, hy = math.cos(math.radians(info["heading"])), -math.sin(math.radians(info["heading"]))
        d.line([(ax, ay), (ax + hx * 60, ay + hy * 60)], fill=(60, 255, 80), width=3)
    im.save(out)


if __name__ == "__main__":
    import sys
    src, out = sys.argv[1], sys.argv[2]
    image = Image.open(src).convert("RGB")
    info = MiniMap().read(image)
    if info is None:
        print("no arrow found")
    else:
        print(f"arrow {info['arrow']}, heading {info['heading']}, floor {info['floor']:.0f}")
        print("free:", {k: v for k, v in info["rays"].items() if k % 45 == 0})
        draw(image, info, out)
