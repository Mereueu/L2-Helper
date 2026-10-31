"""Roam open land (a forest, a field) avoiding trees, rocks and slopes, by
what DINOv2 sees in the game view.

    py -3.14 l2_roam.py <character name> [minutes]     (as administrator)

- The walkable ground round the character (l2_pathview.PathFinder: patches
  that look like the ground beside its feet, connected to it) tells, for every
  direction on the screen, how far the open ground goes before something
  blocks it.
- It walks (W) towards the direction with the most open ground near a
  wandering goal direction (from the minimap's camera cone), which changes
  every so often so it explores instead of circling.
- Something close ahead: stop and turn (right-button drag) to the open side.
- Stuck (the view doesn't change while walking): hold W, A, S, D in turn
  until it moves again.
No left clicks (they would target monsters). Esc stops at once.
Log and pictures: Capture\\roam\\<name>_<time>\\.
"""
import ctypes
import math
import os
import random
import sys
import time

import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_minimap as M  # noqa: E402
import l2_pathview as PV  # noqa: E402
from l2_recorder import find_game  # noqa: E402
from l2_replay import VK  # noqa: E402

VK_ESCAPE = 0x1B
PER_DEG = -5.67  # mouse counts per degree of camera turn (measured)
PX_PER_DEG = 12.1  # 960-wide picture pixels per degree of camera turn (measured)
NEAR_ROWS = 2  # open ground ahead (beyond the character) shorter than this: too close, turn
# Soft curves: a quarter of the remaining error per step, at most ~4 degrees,
# and the steering itself smoothed over the last moments.
TURN_GAIN = 0.25
TURN_MAX = 25  # mouse counts per step
STEER_SMOOTH = 0.3  # share of the new steering reading taken each step
WALK_TURN = 35  # degrees: turning more than this - stop walking while turning
WANDER_SECONDS = (15, 30)  # a new goal direction this often
GOAL_WEIGHT = 0.5  # how much being near the goal direction counts against open ground
STILL_CHANGE = 3.0  # the view changes less than this in 0.6 s: not moving
STUCK_SECONDS = 1.5
UNSTICK_HOLD = 0.7
TURN_SPOT = (0.5, 0.25)  # where the right-button drag starts (share of the view)
CHAR_BOX = (440, 225, 520, 310)  # 960x540: the character and its name tag
CONE_TRUST = 35  # degrees: a cone reading this close to our own count corrects it
user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def open_ground(mask):
    """For each column of the patch grid: how many rows of ground go up from
    the character's feet before something blocks it."""
    fy = int((PV.FEET[1] - PV.AREA[1]) / (PV.AREA[3] - PV.AREA[1]) * PV.GRID[1])
    # The character itself stands in the middle of the view: looked past (not
    # an obstacle), but it doesn't count as open ground either - a rock right
    # behind it must still stop us.
    (x0, y0), (x1, y1) = grid_at(CHAR_BOX[0], CHAR_BOX[1]), grid_at(CHAR_BOX[2], CHAR_BOX[3])
    depth = np.zeros(PV.GRID[0])
    for x in range(PV.GRID[0]):
        n, gap = 0, 0
        for y in range(fy, -1, -1):
            if x0 <= x <= x1 and y0 <= y <= y1:
                continue
            if not mask[y, x]:
                # One odd patch (the glow of a spell, a flower) is not an
                # obstacle; two rows in a row are (a rock, a tree trunk).
                gap += 1
                if gap >= 2:
                    break
                continue
            gap = 0
            n += 1
        depth[x] = n
    return np.convolve(np.pad(depth, 2, mode="edge"), np.ones(5) / 5, mode="valid")


def grid_at(px, py):
    """960x540 picture point -> patch column, row."""
    return (int((px - PV.AREA[0]) / (PV.AREA[2] - PV.AREA[0]) * PV.GRID[0]),
            int((py - PV.AREA[1]) / (PV.AREA[3] - PV.AREA[1]) * PV.GRID[1]))


def column_x(col):
    """Patch column -> 960-wide picture x."""
    return PV.AREA[0] + (col + 0.5) * (PV.AREA[2] - PV.AREA[0]) / PV.GRID[0]


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else "Tatae"
    minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
    folder = os.path.join(r.CAPTURE_DIR, "roam", f"{name}_{time.strftime('%Y-%m-%d_%H-%M-%S')}")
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
    note("loading DINOv2...")
    finder = PV.PathFinder()
    r.switch_to_game(game)
    time.sleep(1.0)
    mm = M.MiniMap()
    held = set()
    focus = {"lost": None}

    def key(k, down):
        r.send_inputs([r.key_event(VK[k], up=not down)])
        (held.add if down else held.discard)(k)

    camera = {"h": None, "odd": []}

    def turn(counts):
        gx, gy, gw, gh = r.game_client_rect(game)
        r.move_mouse(gx + int(gw * TURN_SPOT[0]), gy + int(gh * TURN_SPOT[1]))
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, int(counts), 0)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
        if camera["h"] is not None:
            camera["h"] = (camera["h"] + int(counts) / PER_DEG) % 360

    def release_all():
        for k in list(held):
            key(k, False)

    def check():
        if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
            raise Stop("you pressed Esc")
        if user32.GetForegroundWindow() != game:
            if focus["lost"] is None:
                focus["lost"] = time.monotonic()
            if time.monotonic() - focus["lost"] > 1.5:
                raise Stop("the game isn't in front any more")
        else:
            focus["lost"] = None
        if time.monotonic() - t0 > minutes * 60:
            raise Stop("time is up")

    def grab():
        gx, gy, gw, gh = r.game_client_rect(game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, gw, gh)
        return Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")

    def view_small(image):
        return np.asarray(image.resize((240, 150)).convert("L"), dtype=np.float32)

    def unstick():
        """Hold W, A, S, D in turn until the view changes (moving again)."""
        release_all()
        for k in random.sample(["A", "D"], 2) + ["S", "W"]:
            check()
            before = view_small(grab())
            key(k, True)
            time.sleep(UNSTICK_HOLD)
            key(k, False)
            after = view_small(grab())
            if float(np.abs(after - before).mean()) >= STILL_CHANGE * 1.5:
                note(f"STUCK - {k} freed it")
                return True
        note("STUCK - W, A, S, D didn't free it; turning round")
        turn(120 * PER_DEG)
        return False

    shots, walked, stuck_count = -1, 0, 0
    steer = {"err": 0.0}
    goal, goal_until = None, 0.0
    prev_view, last_view_t, still_since = None, 0.0, time.monotonic()
    try:
        while True:
            check()
            now = time.monotonic()
            image = grab()
            small = image.resize((960, 540))
            mask, _, _ = finder.find(small)
            depth = open_ground(mask)
            info = mm.read(image)
            seen = info["heading"] if info is not None else None
            # The camera's direction: our own added-up turns, corrected by the
            # minimap's cone only when it fits (outdoors the see-through map
            # makes single cone readings unreliable) or several agree.
            if camera["h"] is None:
                camera["h"] = seen
            elif seen is not None:
                if abs(M.angle_diff(seen, camera["h"])) < CONE_TRUST:
                    camera["h"] = (camera["h"] + 0.3 * M.angle_diff(seen, camera["h"])) % 360
                    camera["odd"] = []
                else:
                    camera["odd"] = [s for s in camera["odd"] if abs(M.angle_diff(s, seen)) < 15] + [seen]
                    if len(camera["odd"]) >= 4:  # consistently elsewhere: believe it
                        camera["h"], camera["odd"] = seen, []
            cam = camera["h"]

            # A wandering goal direction (map degrees), new every so often.
            if cam is not None and (goal is None or now > goal_until):
                goal = (cam + random.choice([-1, 1]) * random.uniform(20, 70)) % 360 \
                    if goal is not None else cam
                goal_until = now + random.uniform(*WANDER_SECONDS)
                note(f"new goal direction {goal:.0f} deg (camera {cam:.0f})")
            goal_rel = M.angle_diff(goal, cam) if (goal is not None and cam is not None) else 0.0
            goal_x = 480 - goal_rel * PX_PER_DEG  # + = left on the map = left on the screen

            # The column to head for: lots of open ground, near the goal.
            cols = np.arange(len(depth))
            xs = np.array([column_x(c) for c in cols])
            score = depth / max(1.0, depth.max()) - GOAL_WEIGHT * np.abs(xs - np.clip(goal_x, 100, 860)) / 480
            best = int(np.argmax(score))
            err = (480 - xs[best]) / PX_PER_DEG  # degrees to turn (+ = left)
            centre = float(depth[len(depth) // 2 - 2:len(depth) // 2 + 3].mean())

            if abs(goal_rel) > 60:  # goal far round: turn towards it first
                err = goal_rel
            # Smooth the steering so the path curves softly.
            steer["err"] = (1 - STEER_SMOOTH) * steer["err"] + STEER_SMOOTH * err
            err = steer["err"]
            walk = abs(err) < WALK_TURN and centre >= NEAR_ROWS
            if walk and "W" not in held:
                key("W", True)
            elif not walk and "W" in held:
                key("W", False)
            if abs(err) > 3:
                turn(float(np.clip(err * TURN_GAIN * PER_DEG, -TURN_MAX, TURN_MAX)))
            if not walk and centre < NEAR_ROWS and abs(err) <= 3:
                turn(float(np.clip(40 * PER_DEG, -TURN_MAX, TURN_MAX)))  # blocked straight on: turn left

            # Stuck: walking but the view doesn't change.
            v = view_small(image)
            if now - last_view_t >= 0.6:
                if prev_view is not None and "W" in held:
                    if float(np.abs(v - prev_view).mean()) >= STILL_CHANGE:
                        still_since = now
                else:
                    still_since = now
                prev_view, last_view_t = v, now
            if "W" in held and now - still_since > STUCK_SECONDS:
                stuck_count += 1
                unstick()
                goal_until = 0  # and choose a new goal direction
                still_since, prev_view = time.monotonic(), None
            walked += "W" in held

            if int(now - t0) // 5 != shots:
                shots = int(now - t0) // 5
                note(f"camera {cam if cam is None else round(cam)}  goal {goal if goal is None else round(goal)}"
                     f"  open ahead {centre:.0f} rows  steer {err:+.0f} deg  walking {'W' in held}")
                small.save(os.path.join(folder, f"view_{shots:03d}.jpg"), quality=70)
    except Stop as e:
        note(f"stopped: {e}")
    except Exception:
        import traceback
        note("ERROR:\n" + traceback.format_exc())
    finally:
        release_all()
        note(f"walking {walked} readings, stuck {stuck_count} times")


if __name__ == "__main__":
    main()
