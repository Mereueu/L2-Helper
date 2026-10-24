"""Walk a recorded route by looking at the surroundings (see l2_visual.py).

    py -3.14 l2_navigate.py <route recording> <until seconds of the route> [character]

Holds W and the right mouse button (mouse-look) like you do, checks a few
times a second where along the route it is and how far it's turned off it,
and steers. Stuck (no progress) or lost (nothing recognised): stops walking,
turns the camera step by step, picks the direction that matches the next
part of the route best, and goes on. Esc stops everything at once.
Writes a log and pictures next to the route recording (navigate_*).
"""
import ctypes
import os
import sys
import time

import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_visual as V  # noqa: E402
from l2_recorder import find_game  # noqa: E402

VK_W, VK_ESCAPE = 0x57, 0x1B
CHECK_SECONDS = 0.25
LOOK_AHEAD = 5  # route pictures (~1 s) ahead to steer towards
GAIN = 0.6  # how much of the measured turn to correct per check
MAX_TURN = 25  # mouse counts per check at most (the camera is sensitive: ~2 px a count)
STUCK_SECONDS = 3.0  # no progress along the route this long = stuck
LIMIT_SECONDS = 120  # the whole test at most

user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def main():
    route_dir, until = sys.argv[1], float(sys.argv[2])
    name = sys.argv[3] if len(sys.argv) > 3 else "Thyme"
    log = open(os.path.join(route_dir, "navigate_log.txt"), "w", buffering=1)
    t_start = time.monotonic()

    def note(*a):
        print(f"{time.monotonic() - t_start:6.1f}s", *a, file=log)

    game = find_game(name)
    note("loading the route...")
    route = V.PointRoute(route_dir, every=4)
    end_index = int(np.searchsorted(route.times, until))
    note(f"route: {len(route.times)} pictures, test until {until:g}s (picture {end_index})")
    if not game or user32.GetForegroundWindow() != game:
        note(f"{name} isn't in front - nothing done.")
        return

    held = {"w": False, "right": False}

    def check():
        if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
            raise Stop("you pressed Esc")
        if user32.GetForegroundWindow() != game:
            raise Stop("the game isn't in front any more")
        if time.monotonic() - t_start > LIMIT_SECONDS:
            raise Stop(f"the {LIMIT_SECONDS} s test limit")

    def view():
        gx, gy, gw, gh = r.game_client_rect(game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, 960, 540)
        im = Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")
        return V.view_image(im), im

    def w_key(down):
        if held["w"] != down:
            r.send_inputs([r.key_event(VK_W, up=not down)])
            held["w"] = down

    def right(down):
        if held["right"] != down:
            if down:
                gx, gy, gw, gh = r.game_client_rect(game)
                r.move_mouse(gx + gw // 2, gy + int(gh * 0.62))  # empty ground below the character
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN if down else r.MOUSEEVENTF_RIGHTUP)])
            held["right"] = down

    def turn(dx):
        """Mouse-look by dx counts, in small steps."""
        dx = int(round(dx))
        step = 20 if dx > 0 else -20
        while dx:
            d = step if abs(dx) > abs(step) else dx
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, d, 0)])
            dx -= d
            time.sleep(0.004)

    try:
        # 1. Calibrate: how far the far background shifts for small known
        # mouse turns (the camera orbits the character, so near things move
        # more - only the background shifts evenly).
        ks = []
        for amount in (20, 40):
            before, _ = view()
            right(True)
            time.sleep(0.15)
            turn(amount)
            time.sleep(0.5)
            after, _ = view()
            turn(-amount)
            time.sleep(0.3)
            right(False)
            time.sleep(0.3)
            shift, sure = V.background_shift(after, before)
            note(f"calibration: {amount} mouse counts -> background shift {shift:+.0f} px (sure {sure:.2f})")
            if abs(shift) > 5:
                ks.append(shift / amount)
        if not ks or (len(ks) == 2 and (ks[0] * ks[1] < 0 or max(map(abs, ks)) > 2 * min(map(abs, ks)))):
            note(f"calibration unclear {ks} - stopping.")
            return
        k = float(np.median(ks))  # view pixels per mouse count (sign included)
        note(f"k = {k:.2f} view px per mouse count")

        # 2. Walk.
        pos = 0
        best_pos, best_time = 0, time.monotonic()
        right(True)
        w_key(True)
        n = 0
        while pos < end_index:
            check()
            time.sleep(CHECK_SECONDS)
            v, im = view()
            pos, count, shift_here = route.track(v, pos)
            ahead = min(pos + LOOK_AHEAD, len(route.times) - 1)
            c_ahead, shift_ahead = route.compare(route.describe(v), route.points[ahead])
            shift = shift_ahead if c_ahead >= V.MIN_POINTS else shift_here
            # The far background is the cleaner measure of a turn, when it's clear.
            bg, sure = V.background_shift(v, route.view(ahead))
            if sure >= 0.12 and abs(bg) < 200:
                shift = bg
            if pos > best_pos:
                best_pos, best_time = pos, time.monotonic()
            lost = count < V.MIN_POINTS
            n += 1
            if n % 4 == 0:
                note(f"route {route.times[pos]:6.1f}s  points {count:3d}/{c_ahead:3d}  shift {shift:+5.0f}"
                     + ("  LOST" if lost else ""))
            if n % 20 == 0:
                im.save(os.path.join(route_dir, f"navigate_{n:04d}.jpg"), quality=70)
            if not lost and abs(shift) > 8:
                turn(max(-MAX_TURN, min(MAX_TURN, -GAIN * shift / k)))
            stuck = time.monotonic() - best_time > STUCK_SECONDS
            if stuck or (lost and route.lost >= 8):
                # 3. Stuck or lost: stop, look around, take the best direction.
                note("STUCK - looking around" if stuck else "LOST - looking around")
                w_key(False)
                step = 0.3 * 550 / abs(k)  # about a third of the view per step
                results = []
                for i in range(12):
                    check()
                    turn(step)
                    time.sleep(0.35)
                    v, _ = view()
                    cur = route.describe(v)
                    lo, hi = pos, min(pos + 25, len(route.times))
                    best = max((route.compare(cur, route.points[j])[0], j) for j in range(lo, hi))
                    results.append((best[0], i, best[1]))
                count, i, j = max(results)
                note(f"look-around: best {count} points after {i + 1} steps (route {route.times[j]:.1f}s)")
                turn(-(11 - i) * step)  # back to the best direction
                pos, best_pos, best_time = max(pos, j), max(pos, j), time.monotonic()
                route.lost = 0
                w_key(True)
        note(f"reached route time {route.times[pos]:.1f}s - done")
    except Stop as e:
        note(f"stopped: {e}")
    finally:
        w_key(False)
        right(False)
        _, im = view()
        im.save(os.path.join(route_dir, "navigate_end.jpg"), quality=75)


if __name__ == "__main__":
    main()
