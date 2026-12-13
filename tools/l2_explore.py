"""Explore a dungeon by the minimap, keeping away from walls.

    py -3.14 l2_explore.py <character name> [minutes]     (as administrator)

Like a robot vacuum with a map:
- The minimap (north-up, centred on the character) shows floor light and walls
  dark. Rays from the character's arrow measure how far the floor goes in
  every direction (l2_minimap).
- Where the character has been is remembered: the minimap's shift between
  readings gives the character's own movement, added up into a position, and
  every spot walked is marked on its own map of the dungeon.
- It walks (W, with mouse-look steering) towards the direction that is open
  far and leads to places not yet walked, kept off the walls on both sides.
  Facing a wall: stop and turn. Blocked anyway (the picture doesn't change
  while walking): back up, step aside with A/D, then turn.
Esc stops at once. Log, explored map and pictures: Capture\\explore\\<name>_<time>\\.
"""
import ctypes
import math
import os
import random
import sys
import time

import numpy as np
from PIL import Image, ImageDraw

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_minimap as M  # noqa: E402
from l2_recorder import find_game  # noqa: E402
from l2_replay import VK  # noqa: E402

VK_ESCAPE = 0x1B
TICK = 0.15  # seconds between readings
WALL_NEAR = 22  # map pixels: floor ahead shorter than this = facing a wall
OPEN = 45  # a direction counts as open from this far
TURN_GAIN = 0.6  # share of the heading error turned per reading
TURN_MAX = 70  # mouse counts per reading at most
WALK_TURN = 50  # degrees: turning more than this - stop walking while turning
CENTRE_GAIN = 0.25  # degrees per map pixel of difference between left/right walls
CELL = 6  # map pixels per cell of the explored map
VISITED_RADIUS = 2  # cells marked round the character
# Stuck: walking, but the map moved less than MOVE_MIN pixels in STUCK_MAP_SECONDS.
STUCK_MAP_SECONDS = 1.5
MOVE_MIN = 4.0
UNSTICK_HOLD = 0.7  # seconds each direction key is held while getting unstuck
IDLE_SECONDS = 2.0  # facing the goal but not walking this long: choose another way
PER_DEG_DEFAULT = -5.67  # mouse counts per degree, measured on one character (if calibrating fails)
# Most of the time follow the centre line of the corridors and rooms (drawn
# from the minimap); the rest explore freely by the rays.
LINE_SHARE = 0.0  # off: the rays (distance to walls) steer, not the centre line
MODE_SECONDS = 2.0  # how long one choice (line / free) lasts
LINE_AHEAD = (25, 70)  # map pixels: aim at a centre-line point this far ahead
# Where on the view the turning drag starts (share of width, height); the next
# one is tried when the camera doesn't follow.
TURN_SPOTS = [(0.5, 0.25), (0.3, 0.25), (0.7, 0.25), (0.5, 0.15)]
user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "Main"
    minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 5.0
    folder = os.path.join(r.CAPTURE_DIR, "explore", f"{name}_{time.strftime('%Y-%m-%d_%H-%M-%S')}")
    os.makedirs(folder)
    log = open(os.path.join(folder, "log.txt"), "w", buffering=1)
    t0 = time.monotonic()

    def note(*a):
        print(f"{time.monotonic() - t0:6.1f}s", *a, file=log)

    game = find_game(name)
    if not game:
        note(f"no open game window is known as {name}")
        return
    if not ctypes.windll.shell32.IsUserAnAdmin():
        note("not running as administrator - the game would ignore the keys. Nothing done.")
        return
    r.switch_to_game(game)
    time.sleep(1.0)
    if user32.GetForegroundWindow() != game:
        note(f"{name} isn't in front - nothing done.")
        return

    mm = M.MiniMap()

    def grab_full():
        gx, gy, gw, gh = r.game_client_rect(game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, gw, gh)
        return Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")

    held = set()
    right = {"down": False}
    spot = {"i": 0, "h": None, "since": time.monotonic()}  # where the turning drag starts
    cam = {"h": None}  # the camera's direction (map degrees) - W walks that way
    per_deg_box = [PER_DEG_DEFAULT]  # mouse counts per degree of camera turn

    def key(k, down):
        r.send_inputs([r.key_event(VK[k], up=not down)])
        (held.add if down else held.discard)(k)

    def turn(counts):
        """A camera turn: right button down on open floor ahead, move, up (the
        way the route follower turns - holding the button all the time didn't
        turn the camera here)."""
        gx, gy, gw, gh = r.game_client_rect(game)
        # Upper part of the view (walls, ceiling): no monster or character to click.
        sx, sy = TURN_SPOTS[spot["i"] % len(TURN_SPOTS)]
        r.move_mouse(gx + int(gw * sx), gy + int(gh * sy))
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, int(counts), 0)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
        # The minimap doesn't show the camera (its cone is where the character
        # faces), so the camera's direction is kept by adding up our own turns.
        if cam["h"] is not None:
            cam["h"] = (cam["h"] + int(counts) / per_deg_box[0]) % 360

    def moving():
        return "W" in held

    def release_all():
        for k in list(held):
            key(k, False)
        if right["down"]:
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
            right["down"] = False

    focus = {"lost": None}

    def check():
        if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
            raise Stop("you pressed Esc")
        if user32.GetForegroundWindow() != game:
            # A moment out of focus (an overlay opening, a popup): wait a little.
            if focus["lost"] is None:
                focus["lost"] = time.monotonic()
            if time.monotonic() - focus["lost"] > 1.5:
                raise Stop("the game isn't in front any more")
        else:
            focus["lost"] = None
        if time.monotonic() - t0 > minutes * 60:
            raise Stop("time is up")

    visited = {}  # cell -> times walked
    path = []
    pos = [0.0, 0.0]  # map pixels, east / south
    blocked_dirs = {}  # map angle -> until when it's avoided

    try:
        # 1. Which way does the camera look? The minimap's cone is where the
        # character faces; W walks the way the camera looks - so a short step
        # forward, measured on the map, gives the camera's direction.
        per_deg = per_deg_box[0]
        info = mm.read(grab_full())
        if info is None or info["heading"] is None:
            note("can't find the character's arrow on the minimap - nothing done")
            return
        cam["h"] = info["heading"]
        note(f"arrow at {info['arrow'][0]:.0f},{info['arrow'][1]:.0f}; camera looks"
             f" {cam['h']:.0f} deg; {per_deg:+.2f} mouse counts per degree")

        prev = None
        walk_hist = []  # (time, x, y) while walking: has the map moved lately?
        trail = []  # (time, x, y) of the last moment of walking: which way we really go

        def unstick(h, rays):
            """Hold W, A, S or D in turn - the open side first - until the map
            shows the character moving again."""
            def free_at(a):
                return rays.get(int(round(a / M.RAY_STEP_DEG)) * M.RAY_STEP_DEG % 360, 0)
            sides = sorted([("A", free_at(h + 90)), ("D", free_at(h - 90))], key=lambda s: -s[1])
            order = [sides[0][0], sides[1][0], "S", "W"]
            for k in list(held):
                key(k, False)
            for k in order:
                check()
                before = mm.read(grab_full())
                key(k, True)
                time.sleep(UNSTICK_HOLD)
                key(k, False)
                time.sleep(0.1)
                after = mm.read(grab_full())
                if before is None or after is None:
                    continue
                c = (after["arrow"][0] - after["box"][0], after["arrow"][1] - after["box"][1])
                dx, dy, sure = M.map_shift(after["grey"], before["grey"], c)
                if sure > 0.05 and MOVE_MIN <= math.hypot(dx, dy) < 40:
                    pos[0] -= dx
                    pos[1] -= dy
                    note(f"STUCK going {h:.0f} deg - {k} freed it (moved {math.hypot(dx, dy):.0f} px)")
                    return True
            note(f"STUCK going {h:.0f} deg - W, A, S, D didn't free it; turning round")
            turn(90 * per_deg)
            return False
        target = None
        shots = -1
        mode = {"line": True, "until": 0.0, "used": {"line": 0, "free": 0}}
        idle = {"since": time.monotonic()}  # standing without walking since
        while True:
            check()
            tick = time.monotonic()
            image = grab_full()
            info = mm.read(image)
            if info is None:
                note("arrow not found on the minimap - pausing")
                release_all()
                time.sleep(0.5)
                continue
            # No cone this time (hidden by something): the added-up camera turns.
            h, rays = (info["heading"] if info["heading"] is not None else cam["h"]), info["rays"]
            if h is None:
                time.sleep(0.2)
                continue

            # Where are we: add up how far the map moved (it moves opposite to
            # us) - only while walking, so standing still doesn't creep.
            if prev is not None and moving():
                dx, dy, sure = M.map_shift(info["grey"], prev["grey"],
                                           (info["arrow"][0] - info["box"][0],
                                            info["arrow"][1] - info["box"][1]))
                if sure > 0.05 and math.hypot(dx, dy) < 40:
                    pos[0] -= dx
                    pos[1] -= dy
            prev = info
            # Keep the camera's direction honest: walking with W goes the way
            # the camera looks, so the direction we really move (on the map)
            # and the cone (the character turns to walk) both correct it.
            # The cone shows where the camera looks (= where W walks). Our own
            # added-up turns are only the fallback (cam), corrected by it.
            now = time.monotonic()
            cam["h"] = h
            face = h
            if moving():
                trail.append((now, pos[0], pos[1]))
                while trail and now - trail[0][0] > 0.8:
                    trail.pop(0)
            else:
                trail.clear()
            cell = (int(pos[0] // CELL), int(pos[1] // CELL))
            for cx in range(cell[0] - VISITED_RADIUS, cell[0] + VISITED_RADIUS + 1):
                for cy in range(cell[1] - VISITED_RADIUS, cell[1] + VISITED_RADIUS + 1):
                    visited[(cx, cy)] = visited.get((cx, cy), 0) + 1
            path.append(tuple(pos))

            # Score a direction: open far, leading to unwalked places, rather on
            # than back, not one we were just blocked in.
            now = time.monotonic()

            def score(ang, free):
                fresh = n = 0
                for s in range(20, max(21, int(free)), 8):
                    x = pos[0] + math.cos(math.radians(ang)) * s
                    y = pos[1] - math.sin(math.radians(ang)) * s
                    n += 1
                    fresh += visited.get((int(x // CELL), int(y // CELL)), 0) == 0
                novelty = fresh / n if n else 0.0
                diff = abs(M.angle_diff(ang, h))
                s = (min(free, 120) / 120) * (0.35 + 0.65 * novelty) + 0.25 * math.cos(math.radians(diff))
                if diff > 135:
                    s -= 0.35  # going back: only when nothing else is better
                for a, until in blocked_dirs.items():
                    if until > now and abs(M.angle_diff(ang, a)) < 30:
                        s -= 0.8
                return s

            # Every couple of seconds: follow the centre line (most of the
            # time) or explore freely by the rays (the rest).
            if now >= mode["until"]:
                mode["line"] = random.random() < LINE_SHARE
                mode["until"] = now + MODE_SECONDS
            aim, how = None, "free"
            if mode["line"]:
                # A point on the centre line a little ahead, in the best direction.
                pts, _ = M.centreline(info["walk"], (info["arrow"][0] - info["box"][0],
                                                     info["arrow"][1] - info["box"][1]))
                if len(pts):
                    ax0, ay0 = info["arrow"][0] - info["box"][0], info["arrow"][1] - info["box"][1]
                    d = np.hypot(pts[:, 0] - ax0, pts[:, 1] - ay0)
                    near = (d >= LINE_AHEAD[0]) & (d <= LINE_AHEAD[1])
                    best_pt, best_s = None, -9.0
                    for (x, y) in pts[near][::3]:
                        ang = math.degrees(math.atan2(-(y - ay0), x - ax0)) % 360
                        free = rays.get(int(round(ang / M.RAY_STEP_DEG)) * M.RAY_STEP_DEG % 360, 0)
                        if free < 15:  # behind a wall corner: not reachable straight
                            continue
                        s = score(ang, free)
                        if s > best_s:
                            best_pt, best_s = ang, s
                    if best_pt is not None:
                        aim, how = best_pt, "line"
            if aim is None:
                best, best_score = None, -9.0
                for ang, free in rays.items():
                    if free < WALL_NEAR + 6:
                        continue
                    s = score(ang, free)
                    if s > best_score:
                        best, best_score = ang, s
                if best is None:  # walls all round (or the map unreadable): turn round slowly
                    best = (h + 90) % 360
                # Keep the current goal unless another direction is clearly better.
                if target is not None and rays.get(target, 0) >= WALL_NEAR + 6:
                    if best != target and abs(M.angle_diff(best, target)) < 20:
                        best = target
                target = best
                # Stay in the middle: compare the walls to the left and right of the goal.
                left = rays.get(int((target + 90) % 360 // M.RAY_STEP_DEG * M.RAY_STEP_DEG), 0)
                rgt = rays.get(int((target - 90) % 360 // M.RAY_STEP_DEG * M.RAY_STEP_DEG), 0)
                aim = target + float(np.clip(CENTRE_GAIN * (left - rgt), -15, 15)) \
                    if min(left, rgt) < 40 else target
            else:
                target = int(round(aim / M.RAY_STEP_DEG)) * M.RAY_STEP_DEG % 360
            mode["used"][how] += 1
            err = M.angle_diff(aim, h)  # where to go, against where the cone looks (+ = left)
            ahead = rays.get(int(round(h / M.RAY_STEP_DEG)) * M.RAY_STEP_DEG % 360, 0)

            if abs(err) < 15:  # nearly facing the goal: its own direction counts too
                ahead = max(ahead, rays.get(int(round(aim / M.RAY_STEP_DEG)) * M.RAY_STEP_DEG % 360, 0))

            # Walk (W) when facing roughly the right way and not into a wall;
            # steer like a joystick with right-button holds and drags (drag
            # right = steer right, left = left). No left clicks: they would
            # target monsters.
            walk = abs(err) < WALK_TURN and ahead >= WALL_NEAR
            # Standing still while facing the goal (it isn't walkable after all):
            # give that direction up for a while and choose another.
            if walk or abs(err) >= 15:
                idle["since"] = now
            elif now - idle["since"] > IDLE_SECONDS:
                blocked_dirs[target] = now + 6.0
                note(f"can't go {target} deg (walls too close) - choosing another way")
                idle["since"] = now
            if walk and "W" not in held:
                key("W", True)
            elif not walk and "W" in held:
                key("W", False)
            if abs(err) > 3:
                turn(float(np.clip(err * TURN_GAIN * per_deg, -TURN_MAX, TURN_MAX)))

            # Stuck: walking, but the map hasn't moved for a moment. Hold one
            # direction after another (W, A, S, D) until the map moves again.
            if moving():
                walk_hist.append((now, pos[0], pos[1]))
                while walk_hist and now - walk_hist[0][0] > STUCK_MAP_SECONDS:
                    walk_hist.pop(0)
                span = now - walk_hist[0][0]
                moved = math.hypot(pos[0] - walk_hist[0][1], pos[1] - walk_hist[0][2])
                if span >= STUCK_MAP_SECONDS * 0.9 and moved < MOVE_MIN:
                    blocked_dirs[round(h / 5) * 5 % 360] = now + 4.0
                    unstick(h, rays)
                    walk_hist.clear()
                    prev = None  # the next map shift is measured from a fresh reading
            else:
                walk_hist.clear()

            if int(now - t0) // 5 != shots:
                shots = int(now - t0) // 5
                note(f"pos ({pos[0]:+.0f},{pos[1]:+.0f})  {how:4s}  camera {h:3.0f}"
                     f"  goal {target:3.0f}"
                     f"  off {err:+4.0f}  moving {moving()}  explored {len(visited)} cells")
                image.resize((960, 600)).save(os.path.join(folder, f"view_{shots:03d}.jpg"), quality=70)
            time.sleep(max(0.0, TICK - (time.monotonic() - tick)))
    except Stop as e:
        note(f"stopped: {e}")
    except Exception:
        import traceback
        note("ERROR:\n" + traceback.format_exc())
    finally:
        release_all()
        # The explored map: every walked cell, and the path.
        if path:
            xs = [p[0] for p in path]
            ys = [p[1] for p in path]
            x0, y0 = min(xs) - 60, min(ys) - 60
            w, h = int(max(xs) - x0 + 60), int(max(ys) - y0 + 60)
            im = Image.new("RGB", (max(w, 50), max(h, 50)), (20, 24, 30))
            d = ImageDraw.Draw(im)
            for (cx, cy) in visited:
                d.rectangle([cx * CELL - x0, cy * CELL - y0, (cx + 1) * CELL - x0, (cy + 1) * CELL - y0],
                            fill=(40, 90, 70))
            d.line([(x - x0, y - y0) for x, y in path], fill=(80, 255, 120), width=2)
            d.ellipse([path[0][0] - x0 - 4, path[0][1] - y0 - 4, path[0][0] - x0 + 4, path[0][1] - y0 + 4],
                      fill=(255, 220, 60))
            im.save(os.path.join(folder, "explored_map.png"))
        used = mode["used"] if "mode" in locals() else {"line": 0, "free": 0}
        total = max(1, used["line"] + used["free"])
        note(f"explored {len(visited)} cells, walked {len(path)} readings;"
             f" followed the centre line {100 * used['line'] / total:.0f}% of the time")


if __name__ == "__main__":
    main()
