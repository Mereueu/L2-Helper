"""Show what DINOv2 sees as the walkable path, live over the game.

    py -3.14 l2_pathview.py <character name>          live overlay (Esc in this console window: Ctrl+C)
    py -3.14 l2_pathview.py --test <out folder> <picture> ...   draw it on saved pictures

How: DINOv2 describes every small patch of the game view. The patches just
under the character's feet are known floor; the walkable path is every patch
connected to them that looks like the same floor. Its left/right edges per row
are the path's borders, their middle the path line.

The overlay is click-through and hidden from screen capture, so the follower's
pictures never contain its lines.
"""
import ctypes
import os
import sys
import threading
import time
from ctypes import wintypes as wt

import numpy as np
from PIL import Image, ImageDraw

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# The part of a 960x540 game picture that is looked at: the game world from
# the top bar down to the skill bar, almost full width.
AREA = (100, 40, 860, 400)
PATCH = 14
GRID = (54, 26)  # patches across / down (network input 756 x 364)
FEET = (480, 300)  # 960x540: just under the character (it stands in the middle)
SEED = (3, 2)  # patches around FEET (half width / half height) that are floor
SIMILAR = 0.6  # a patch this alike the floor under the feet counts as path (rock bases ~0.55)
# Where the ground is sampled (960x540 boxes x0, y0, x1, y1): left and right
# of the character and just below it.
GROUND_SEED = [(330, 300, 420, 360), (540, 300, 630, 360), (440, 345, 520, 380)]


class PathFinder:
    def __init__(self, model=None):
        import l2_place as P
        self.model = model or P.PlaceModel()
        self.torch = self.model.torch

    def features(self, image):
        """Patch descriptions (rows x cols x 384, unit length) of a full game picture."""
        torch, m = self.torch, self.model
        if image.size != (960, 540):
            image = image.resize((960, 540))
        crop = image.convert("RGB").crop(AREA).resize((GRID[0] * PATCH, GRID[1] * PATCH),
                                                      Image.BILINEAR)
        a = np.asarray(crop, dtype=np.float32)[None] / 255
        x = torch.from_numpy(a).to(m.device).permute(0, 3, 1, 2)
        x = ((x - m.mean) / m.std).to(m.dtype)
        with torch.no_grad():
            tokens = m.net(pixel_values=x).last_hidden_state.float()[0, 1:]
        grid = tokens.view(GRID[1], GRID[0], -1)
        return torch.nn.functional.normalize(grid, dim=2)

    def find(self, image):
        """(walkable mask rows x cols, borders) - borders: list of (row, left col,
        right col) of the path connected to the feet, from near to far."""
        f = self.features(image)
        fx = (FEET[0] - AREA[0]) / (AREA[2] - AREA[0]) * GRID[0]
        fy = (FEET[1] - AREA[1]) / (AREA[3] - AREA[1]) * GRID[1]
        cx, cy = int(fx), int(fy)

        def to_grid(px, py):
            return (int((px - AREA[0]) / (AREA[2] - AREA[0]) * GRID[0]),
                    int((py - AREA[1]) / (AREA[3] - AREA[1]) * GRID[1]))

        # The ground sample: patches beside and just below the character -
        # not the character itself or the glow round it.
        cells = []
        for x0, y0, x1, y1 in GROUND_SEED:
            (gx0, gy0), (gx1, gy1) = to_grid(x0, y0), to_grid(x1, y1)
            cells += [(y, x) for y in range(max(0, gy0), min(GRID[1], gy1 + 1))
                      for x in range(max(0, gx0), min(GRID[0], gx1 + 1))]
        seed = self.torch.stack([f[y, x] for y, x in cells])
        floor = self.torch.nn.functional.normalize(seed.mean(0), dim=0)
        sim = (f @ floor).cpu().numpy()
        like = sim >= SIMILAR
        # The character's own spot counts as ground (it stands on it).
        like[max(0, cy - SEED[1]):cy + SEED[1] + 1, max(0, cx - SEED[0]):cx + SEED[0] + 1] = True
        # Grow from the feet and the ground sample over neighbouring ground-like patches only.
        mask = np.zeros_like(like)
        stack = [(y, x) for y, x in cells if like[y, x]] + [(cy, cx)]
        for y, x in stack:
            mask[y, x] = True
        while stack:
            y, x = stack.pop()
            for ny, nx in ((y - 1, x), (y + 1, x), (y, x - 1), (y, x + 1)):
                if 0 <= ny < GRID[1] and 0 <= nx < GRID[0] and like[ny, nx] and not mask[ny, nx]:
                    mask[ny, nx] = True
                    stack.append((ny, nx))
        borders = []
        for y in range(cy, -1, -1):  # from the feet away into the distance
            cols = np.flatnonzero(mask[y])
            if len(cols) == 0:
                break
            # The stretch of this row that contains (or is nearest) the last centre.
            centre = borders[-1][1:] if borders else (cx, cx)
            mid = (centre[0] + centre[1]) / 2
            runs = np.split(cols, np.flatnonzero(np.diff(cols) > 1) + 1)
            run = min(runs, key=lambda r: 0 if r[0] <= mid <= r[-1] else min(abs(r[0] - mid), abs(r[-1] - mid)))
            borders.append((y, int(run[0]), int(run[-1])))
        return mask, sim, borders


def to_picture(row, col_left, col_right, width=960, height=540):
    """Patch row/cols -> 960x540 picture coordinates (left x, right x, y)."""
    sx = (AREA[2] - AREA[0]) / GRID[0]
    sy = (AREA[3] - AREA[1]) / GRID[1]
    y = AREA[1] + (row + 0.5) * sy
    return (AREA[0] + col_left * sx, AREA[0] + (col_right + 1) * sx, y)


def smooth(values, k=3):
    if len(values) < k:
        return values
    pad = np.pad(np.asarray(values, float), (k // 2, k // 2), mode="edge")
    return list(np.convolve(pad, np.ones(k) / k, mode="valid"))


def path_lines(borders):
    """Three polylines in 960x540 coordinates: left border, path line, right border."""
    pts = [to_picture(*b) for b in borders]
    if len(pts) < 2:
        return [], [], []
    left = smooth([p[0] for p in pts])
    right = smooth([p[1] for p in pts])
    ys = [p[2] for p in pts]
    mid = [(a + b) / 2 for a, b in zip(left, right)]
    return list(zip(left, ys)), list(zip(mid, ys)), list(zip(right, ys))


def draw_test(finder, path, out):
    im = Image.open(path).convert("RGB").resize((960, 540))
    mask, sim, borders = finder.find(im)
    over = im.copy()
    d = ImageDraw.Draw(over, "RGBA")
    sx = (AREA[2] - AREA[0]) / GRID[0]
    sy = (AREA[3] - AREA[1]) / GRID[1]
    for y, x in zip(*np.nonzero(mask)):
        x0, y0 = AREA[0] + x * sx, AREA[1] + y * sy
        d.rectangle([x0, y0, x0 + sx, y0 + sy], fill=(0, 255, 120, 50))
    left, mid, right = path_lines(borders)
    for line, colour in ((left, (255, 40, 40)), (right, (255, 40, 40)), (mid, (40, 255, 80))):
        if len(line) >= 2:
            d.line(line, fill=colour + (255,), width=3)
    d.rectangle(AREA, outline=(255, 255, 0, 120))
    over.save(os.path.join(out, os.path.basename(path)), quality=85)


# ---------------------------------------------------------------- live overlay
user32 = ctypes.WinDLL("user32", use_last_error=True)
gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
WDA_EXCLUDEFROMCAPTURE = 0x11


def live(name):
    import tkinter as tk
    import random_clicker as r
    from l2_recorder import find_game
    game = find_game(name)
    if not game:
        print(f"No open game window is known as {name}.")
        return 1
    print("Loading DINOv2...", flush=True)
    finder = PathFinder()
    print("Path view on. Close this window (or Ctrl+C) to stop.", flush=True)
    key = "#010203"  # transparent colour
    root = tk.Tk()
    root.overrideredirect(True)
    root.attributes("-topmost", True)
    root.attributes("-transparentcolor", key)
    root.configure(bg=key)
    canvas = tk.Canvas(root, bg=key, highlightthickness=0)
    canvas.pack(fill="both", expand=True)
    root.update_idletasks()
    hwnd = user32.GetParent(root.winfo_id()) or root.winfo_id()
    GWL_EXSTYLE, WS_EX_LAYERED, WS_EX_TRANSPARENT = -20, 0x80000, 0x20
    WS_EX_NOACTIVATE, WS_EX_TOOLWINDOW = 0x08000000, 0x80
    user32.GetWindowLongW.restype = ctypes.c_long
    style = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
    # Click-through, never takes the focus from the game, not in the taskbar.
    user32.SetWindowLongW(hwnd, GWL_EXSTYLE, style | WS_EX_LAYERED | WS_EX_TRANSPARENT
                          | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW)
    user32.SetWindowDisplayAffinity(hwnd, WDA_EXCLUDEFROMCAPTURE)  # not in screenshots
    gx, gy, gw, gh = r.game_client_rect(game)
    root.geometry(f"{gw}x{gh}+{gx}+{gy}")  # cover the game from the start
    user32.ShowWindow(hwnd, 4)  # SW_SHOWNOACTIVATE
    user32.SetWindowPos(hwnd, -1, 0, 0, 0, 0, 0x2 | 0x1 | 0x10)  # topmost, no move/size/activate
    if user32.GetForegroundWindow() != game:
        r.switch_to_game(game)
    latest = {"lines": None, "rect": None, "ms": 0}

    def work():
        while True:
            try:
                if user32.GetForegroundWindow() != game:
                    latest["lines"] = None
                    time.sleep(0.2)
                    continue
                t = time.monotonic()
                gx, gy, gw, gh = r.game_client_rect(game)
                w, h, b = r.capture_scaled(gx, gy, gw, gh, 960, 540)
                im = Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")
                _, _, borders = finder.find(im)
                latest.update(lines=path_lines(borders), rect=(gx, gy, gw, gh),
                              ms=int((time.monotonic() - t) * 1000))
            except Exception as e:  # keep the view running
                print("path view:", e, flush=True)
                time.sleep(0.5)

    threading.Thread(target=work, daemon=True).start()

    def paint():
        canvas.delete("all")
        lines, rect = latest["lines"], latest["rect"]
        if lines and rect:
            gx, gy, gw, gh = rect
            root.geometry(f"{gw}x{gh}+{gx}+{gy}")
            fx, fy = gw / 960, gh / 540
            left, mid, right = lines
            # The path in green, its borders in red.
            for line, colour, width in ((left, "#ff2828", 3), (right, "#ff2828", 3),
                                        (mid, "#28ff50", 3)):
                if len(line) >= 2:
                    canvas.create_line(*[v for x, y in line for v in (x * fx, y * fy)],
                                       fill=colour, width=width, smooth=True)
            x0, y0 = AREA[0] * fx, AREA[1] * fy
            canvas.create_text(x0 + 4, y0 + 4, anchor="nw", fill="#ffff60",
                               text=f"DINOv2 path  {latest['ms']} ms", font=("Segoe UI", 9))
        root.after(100, paint)

    paint()
    root.mainloop()
    return 0


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--test":
        out = sys.argv[2]
        os.makedirs(out, exist_ok=True)
        finder = PathFinder()
        for p in sys.argv[3:]:
            draw_test(finder, p, out)
        print(f"drawn {len(sys.argv) - 3} pictures into {out}")
    else:
        sys.exit(live(sys.argv[1] if len(sys.argv) > 1 else "BUGMafia"))
