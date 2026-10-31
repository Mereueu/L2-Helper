"""Read the Lineage II minimap: where the character is, which way the camera
looks, and how far the floor goes in every direction before a wall.

The minimap is north-up and centred on the character (the orange arrow); the
pale cone from the arrow is the camera's view. Corridors and rooms are drawn
light, walls and the void dark.

All coordinates here are in full game-window pixels.
"""
import math

import numpy as np
from PIL import Image

SEARCH = (0.65, 0.0, 1.0, 0.45)  # where to look for the minimap (share of the window)
ARROW_SIZE = (60, 260)  # pixels in the arrow's (slightly widened) orange clump
RAY_STEP_DEG = 5
RAY_MAX = 150  # pixels: stay inside the minimap (it reaches ~170+ px round the arrow)
WALL_RUN = 3  # this many dark pixels in a row along a ray = a wall


def find_arrow(a, ox, oy):
    """Centre of the orange character arrow in RGB array a (offset ox, oy)."""
    r, g, b = a[..., 0].astype(int), a[..., 1].astype(int), a[..., 2].astype(int)
    import cv2
    # The arrow is small, gold-orange (about 180,134,65), its tip paler.
    orange = ((r > 140) & (g > 80) & (g < 180) & (b < 110) & (r - b > 85)).astype(np.uint8)
    n, _, stats, centres = cv2.connectedComponentsWithStats(
        cv2.dilate(orange, np.ones((5, 5), np.uint8)))
    # Its clump is ~100-200 pixels: not the big moon icon at the map's corner
    # (~400), not the small icons along the screen's right edge.
    found = [(stats[i][4], centres[i]) for i in range(1, n)
             if ARROW_SIZE[0] <= stats[i][4] <= ARROW_SIZE[1] and centres[i][0] < a.shape[1] - 50]
    if not found:
        return None
    _, (cx, cy) = max(found, key=lambda f: f[0])
    return float(cx) + ox, float(cy) + oy


def cone_heading(a, ax, ay, ox, oy, radius=45):
    """Map angle (degrees, 0 = east, 90 = north) the camera looks to: the pale
    cone's pixels around the arrow."""
    x0, y0 = int(ax - ox - radius), int(ay - oy - radius)
    part = a[max(0, y0):y0 + 2 * radius, max(0, x0):x0 + 2 * radius].astype(np.float32)
    r, g, b = part[..., 0], part[..., 1], part[..., 2]
    dx = np.arange(part.shape[1])[None, :] + max(0, x0) - (ax - ox)
    dy = np.arange(part.shape[0])[:, None] + max(0, y0) - (ay - oy)
    d = np.hypot(dx, dy)
    ring = (d > 12) & (d < radius)  # past the arrow itself, within the cone's reach
    # The cone is a translucent yellow light: clearly warmer (red over blue)
    # than the teal floor and walls round it.
    warm = r - b
    base = np.median(warm[ring])
    # (yellow: green almost as strong as red - monsters' red dots are not)
    cone = ring & (warm > base + 30) & (r > 110) & (g > 0.75 * r)
    if cone.sum() < 12:
        return None
    wsum = (warm - base)[cone]  # the brighter the light, the more it counts
    mx = float((dx * np.ones_like(d))[cone] @ wsum / wsum.sum())
    my = float((dy * np.ones_like(d))[cone] @ wsum / wsum.sum())
    return math.degrees(math.atan2(-my, mx)) % 360


class MiniMap:
    def __init__(self):
        self.floor = None  # brightness of the floor the character stands on
        self.arrow = None  # where the arrow was last found

    def read(self, image):
        """image: full-size RGB PIL picture of the game window. Returns dict
        with arrow (x, y), heading (deg) and rays {angle: free pixels}, or None."""
        w, h = image.size
        box = (int(SEARCH[0] * w), int(SEARCH[1] * h), int(SEARCH[2] * w), int(SEARCH[3] * h))
        a = np.asarray(image.crop(box).convert("RGB"))
        arrow = None
        if self.arrow is not None:  # it stays put (the map is centred on it): look there first
            ax0, ay0 = int(self.arrow[0] - box[0]), int(self.arrow[1] - box[1])
            x0, y0 = max(0, ax0 - 30), max(0, ay0 - 30)
            arrow = find_arrow(a[y0:ay0 + 30, x0:ax0 + 30], box[0] + x0, box[1] + y0)
        if arrow is None:
            arrow = find_arrow(a, box[0], box[1])
        if arrow is None:
            return None
        self.arrow = arrow
        heading = cone_heading(a, *arrow, box[0], box[1])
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
