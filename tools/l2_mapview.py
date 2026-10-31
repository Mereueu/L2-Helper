"""Draw what the explorer sees on the minimap, live: red rays from the
character to the nearest wall in every direction (its collision detection).

    py -3.14 l2_mapview.py <character name>

The same rays l2_explore steers by (l2_minimap). The
overlay is click-through, never takes the focus and is hidden from screen
capture (so the explorer's minimap readings never see it).
"""
import ctypes
import math
import os
import sys
import threading
import time

import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

user32 = ctypes.WinDLL("user32", use_last_error=True)
WDA_EXCLUDEFROMCAPTURE = 0x11
GWL_EXSTYLE = -20
WS_EX_LAYERED, WS_EX_TRANSPARENT, WS_EX_TOOLWINDOW, WS_EX_NOACTIVATE = 0x80000, 0x20, 0x80, 0x08000000
SW_SHOWNOACTIVATE = 4
HWND_TOPMOST = -1
SWP_NOMOVE, SWP_NOSIZE, SWP_NOACTIVATE = 0x2, 0x1, 0x10


def main(name):
    import tkinter as tk
    import random_clicker as r
    import l2_minimap as M
    from l2_recorder import find_game
    game = find_game(name)
    if not game:
        print(f"No open game window is known as {name}.")
        return 1
    gx, gy, gw, gh = r.game_client_rect(game)
    box = (int(M.SEARCH[0] * gw), int(M.SEARCH[1] * gh), int(M.SEARCH[2] * gw), int(M.SEARCH[3] * gh))
    bw, bh = box[2] - box[0], box[3] - box[1]

    key = "#010203"  # transparent colour
    root = tk.Tk()
    root.withdraw()  # set it up hidden, then show it without taking the focus
    root.overrideredirect(True)
    root.attributes("-topmost", True)
    root.attributes("-transparentcolor", key)
    root.configure(bg=key)
    root.geometry(f"{bw}x{bh}+{gx + box[0]}+{gy + box[1]}")
    canvas = tk.Canvas(root, bg=key, highlightthickness=0, width=bw, height=bh)
    canvas.pack(fill="both", expand=True)
    root.update_idletasks()
    hwnd = user32.GetParent(root.winfo_id()) or root.winfo_id()
    user32.GetWindowLongW.restype = ctypes.c_long
    style = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
    user32.SetWindowLongW(hwnd, GWL_EXSTYLE, style | WS_EX_LAYERED | WS_EX_TRANSPARENT
                          | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE)
    user32.SetWindowDisplayAffinity(hwnd, WDA_EXCLUDEFROMCAPTURE)
    user32.ShowWindow(hwnd, SW_SHOWNOACTIVATE)
    user32.SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE)
    if user32.GetForegroundWindow() != game:
        r.switch_to_game(game)
    print("Centre-line view on. Close this window (or Ctrl+C) to stop.", flush=True)

    mm = M.MiniMap()
    latest = {"pts": None, "arrow": None}

    def work():
        while True:
            try:
                if user32.GetForegroundWindow() != game:
                    latest["pts"] = None
                    time.sleep(0.3)
                    continue
                gx, gy, gw, gh = r.game_client_rect(game)
                w, h, b = r.capture_scaled(gx, gy, gw, gh, gw, gh)
                image = Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")
                info = mm.read(image)
                if info is None:
                    latest["pts"] = None
                else:
                    ax, ay = info["arrow"][0] - info["box"][0], info["arrow"][1] - info["box"][1]
                    latest.update(pts=info["rays"], arrow=(ax, ay))
            except Exception as e:  # keep the view running
                print("centre-line view:", e, flush=True)
            time.sleep(0.2)

    threading.Thread(target=work, daemon=True).start()

    def paint():
        canvas.delete("all")
        rays, arrow = latest["pts"], latest["arrow"]
        if rays and arrow:
            ax, ay = arrow
            for ang, free in rays.items():  # how far the floor goes before a wall
                dx, dy = math.cos(math.radians(ang)), -math.sin(math.radians(ang))
                canvas.create_line(ax, ay, ax + dx * free, ay + dy * free, fill="#ff3c3c", width=1)
        root.after(150, paint)

    paint()
    root.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "Tatae"))
