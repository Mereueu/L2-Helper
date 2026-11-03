"""Read the character's position from the game's small Map window (it stays
open next to the minimap): where /loc can't be used, and without typing.

The Map window shows the world map, following the character in small jumps;
the character's arrow sits near its middle. So:
  - the map's own movement between readings (phase correlation of the map
    picture) is added up as `offset` (window pixels);
  - the arrow's place in the window is found by its orange colour;
  - the character's spot on the map = arrow - offset  (map pixels, north up).
World coordinates come from a calibration with /loc readings:
  world x = scale * map x + bx,   world y = scale * map y + by
(the scale depends on the map's zoom - keep the zoom as it was calibrated).

The window is found by its button row at the bottom (mapwin_buttons.png),
wherever it has been moved.
"""
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
BUTTONS = os.path.join(getattr(sys, "_MEIPASS", HERE), "mapwin_buttons.png")
# The map picture inside the window, relative to the button row's top-left
# corner (x0, y0, x1, y1): below the title bar, above the clock/region line.
CONTENT = (-7, -261, 297, -31)
FOUND_AT_LEAST = 0.7  # template match needed to trust where the window is
ARROW_SIZE = (40, 400)  # pixels in the arrow's orange clump (with its view cone)
SMOOTH = 7  # readings in the median (about a second at ~6 readings a second)


def _orange(a):
    r, g, b = a[..., 0].astype(int), a[..., 1].astype(int), a[..., 2].astype(int)
    return ((r > 170) & (g > 90) & (g < 190) & (b < 110) & (r - b > 80)).astype(np.uint8)


class MapWindow:
    def __init__(self):
        import cv2
        self.cv2 = cv2
        from PIL import Image
        self.template = cv2.cvtColor(np.asarray(Image.open(BUTTONS).convert("RGB")), cv2.COLOR_RGB2GRAY)
        self.box = None  # content box in the game picture (x0, y0, x1, y1)
        self.prev = None  # previous content picture (grey) for the map's movement
        self.offset = np.zeros(2)  # how far the map has moved since we started (window px)
        self.arrow = None  # last arrow spot in the content (px)
        self.recent = []  # last map spots, for smoothing

    def find(self, image):
        """Locate the Map window in a full game picture (PIL RGB). True if found."""
        cv2 = self.cv2
        grey = cv2.cvtColor(np.asarray(image), cv2.COLOR_RGB2GRAY)
        res = cv2.matchTemplate(grey, self.template, cv2.TM_CCOEFF_NORMED)
        _, best, _, (x, y) = cv2.minMaxLoc(res)
        if best < FOUND_AT_LEAST:
            self.box = None
            return False
        box = (x + CONTENT[0], y + CONTENT[1], x + CONTENT[2], y + CONTENT[3])
        if self.box is not None and box != self.box:
            self.prev = None  # the window was moved: start the movement afresh
        self.box = box
        return True

    def read(self, image):
        """One reading from a full game picture. Returns the character's map
        spot (x, y in map px) or None (window not found / no arrow)."""
        cv2 = self.cv2
        if self.box is None and not self.find(image):
            return None
        x0, y0, x1, y1 = self.box
        a = np.asarray(image)[max(0, y0):y1, max(0, x0):x1]
        if a.shape[0] < 50 or a.shape[1] < 50:
            return None
        grey = cv2.cvtColor(a, cv2.COLOR_RGB2GRAY).astype(np.float32)
        # The arrow (and its cone) move within the map picture: leave it out
        # of the map's movement by blurring its spot.
        arrow = self._arrow(a)
        g2 = grey.copy()
        if arrow is not None:
            ax, ay = int(arrow[0]), int(arrow[1])
            g2[max(0, ay - 25):ay + 25, max(0, ax - 25):ax + 25] = grey.mean()
        if self.prev is not None and self.prev.shape == g2.shape:
            win = cv2.createHanningWindow(g2.shape[::-1], cv2.CV_32F)
            (dx, dy), sure = cv2.phaseCorrelate(self.prev, g2, win)
            if sure > 0.2 and math.hypot(dx, dy) < 60:
                self.offset += (dx, dy)
        self.prev = g2
        if arrow is None:
            return None
        self.arrow = arrow
        spot = (arrow[0] - self.offset[0], arrow[1] - self.offset[1])
        # The arrow turns with the character, which wobbles its centre by a
        # few pixels: the median of the last readings is steadier.
        self.recent.append(spot)
        self.recent = self.recent[-SMOOTH:]
        return (float(np.median([s[0] for s in self.recent])), float(np.median([s[1] for s in self.recent])))

    def _arrow(self, a):
        """The arrow's centre in the content picture: the orange clump nearest
        to where it was (or to the middle)."""
        cv2 = self.cv2
        n, _, st, cen = cv2.connectedComponentsWithStats(cv2.dilate(_orange(a), np.ones((3, 3), np.uint8)))
        blobs = [(cen[k][0], cen[k][1]) for k in range(1, n) if ARROW_SIZE[0] <= st[k][4] <= ARROW_SIZE[1]]
        if not blobs:
            return None
        ref = self.arrow if self.arrow is not None else (a.shape[1] / 2, a.shape[0] / 2)
        k = min(range(1, n), key=lambda i: math.dist(cen[i], ref)
                if ARROW_SIZE[0] <= st[i][4] <= ARROW_SIZE[1] else 1e9)
        if self.arrow is not None and math.dist(cen[k], ref) > 60:
            return None  # nothing near where the arrow was: not sure
        # The middle of the clump's bounding box: steadier than the centre of
        # its pixels while the arrow turns.
        x, y, w, h = st[k][:4]
        return (x + w / 2, y + h / 2)


class Calibration:
    """world = scale * map + (bx, by); fitted from (map spot, /loc) pairs."""

    PATH = os.path.join(os.path.dirname(os.path.abspath(sys.executable)) if getattr(sys, "frozen", False)
                        else os.path.dirname(HERE), "map_calibration.json")

    def __init__(self):
        self.pairs = []  # [((mx, my), (wx, wy))]
        self.scale = None
        self.b = None
        try:
            with open(self.PATH, encoding="utf-8") as f:
                self.scale = float(json.load(f)["scale"])
        except (OSError, ValueError, KeyError):
            pass

    def add(self, map_xy, world_xy):
        self.pairs.append((tuple(map_xy), tuple(world_xy)))
        self.pairs = self.pairs[-12:]
        self._fit()

    def _fit(self):
        pairs = self.pairs
        # The scale from pairs far enough apart (on the map) to measure it.
        far = [(a, b) for i, a in enumerate(pairs) for b in pairs[i + 1:]
               if math.dist(a[0], b[0]) >= 8]
        if far:
            ratios = [math.dist(a[1], b[1]) / math.dist(a[0], b[0]) for a, b in far]
            self.scale = float(np.median(ratios))
            try:
                with open(self.PATH, "w", encoding="utf-8") as f:
                    json.dump({"scale": self.scale}, f)
            except OSError:
                pass
        if self.scale:
            # The offset from all pairs (the newest count most).
            bx = [w[0] - self.scale * m[0] for m, w in pairs]
            by = [w[1] - self.scale * m[1] for m, w in pairs]
            self.b = (float(np.median(bx[-5:])), float(np.median(by[-5:])))

    def ready(self):
        return self.scale is not None and self.b is not None

    def world(self, map_xy):
        return (self.scale * map_xy[0] + self.b[0], self.scale * map_xy[1] + self.b[1])
