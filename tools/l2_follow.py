"""Walk a recorded route: replay your recorded walk, kept in step by vision.

    py -3.14 l2_follow.py <route recording> <until route seconds> [character]

- The replay clock runs with real time and plays back your W/A/S/D and
  mouse-look at the same points of the route.
- Vision (l2_visual.RouteMemory) checks a few times a second where along the
  route the character really is: behind (a monster blocked it) -> the clock
  slows down or waits; ahead -> it catches up. Off course -> small extra turns.
- Stuck (no progress) -> stop, look around, line up with the route, go on.
- Feedback loop: confident views are saved as an "experience" of the route,
  so the next run recognises every spot better (failed runs kept apart).
Esc stops everything at once. Log and pictures: <recording>\\follow_*.
"""
import ctypes
import os
import sys
import threading
import time

import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_visual as V  # noqa: E402
from l2_recorder import find_game  # noqa: E402
from l2_replay import load_plan, VK  # noqa: E402

VK_ESCAPE = 0x1B
SYNC_GAIN = 0.8  # how strongly the clock follows what vision sees
MAX_RATE = 1.5  # clock speed limits (x real time)
FIX_TURN_MAX = 15  # extra mouse counts per check to correct the heading
STUCK_SECONDS = 3.5  # vision sees no progress this long while walking = stuck
# The hall, the corridor and its lit doorway are close-up and look alike all
# round, but your recorded walk gets through them reliably on its own: until
# this route time it's a plain replay (no vision corrections, no stuck checks).
VISION_FROM = 28.0
# From there on vision drives (like a self-driving car): the recording is only
# the map of what each spot looks like and where W is held - its mouse turns
# and A/D aren't played back any more.
LOOK_AHEAD = 1.0  # steer towards the route this many seconds ahead
STEER_GAIN = 0.6  # share of the measured turn corrected per check
STEER_MAX = 25  # mouse counts per check at most (~50 view px)
LOST_SECONDS = 4.0  # not recognised this long: stop and look around
user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def main():
    folder, until = sys.argv[1], float(sys.argv[2])
    name = sys.argv[3] if len(sys.argv) > 3 else "Thyme"
    log = open(os.path.join(folder, "follow_log.txt"), "w", buffering=1)
    t_start = time.monotonic()

    def note(*a):
        print(f"{time.monotonic() - t_start:6.1f}s", *a, file=log)

    game = find_game(name)
    note("loading the route and its experiences...")
    route = V.RouteMemory(folder)
    note(f"route: {len(route.times)} pictures ({route.experiences} earlier runs learned from)")
    plan = [p for p in load_plan(folder, absolute=True) if p[0] <= until + 1]
    if not game or user32.GetForegroundWindow() != game:
        note(f"{name} isn't in front - nothing done.")
        return
    limit = until - plan[0][0] + 120

    state = {"vis_t": None, "count": 0, "shift": 0.0, "sure": 0.0, "pt_shift": 0.0,
             "pt_count": 0, "image": None, "stop": False}
    lock = threading.Lock()
    clock = {"t": plan[0][0]}  # route time the replay is at

    def grab():
        gx, gy, gw, gh = r.game_client_rect(game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, 960, 540)
        return Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")

    def vision():
        """Background: where along the route are we, and how far turned off it."""
        while not state["stop"]:
            image = grab()
            v = V.view_image(image)
            t_now = clock["t"]
            t_vis, count, _ = route.locate(v, t_now)
            here = t_vis if count >= V.MIN_POINTS else t_now
            # Where we should be heading: the route about a second ahead.
            j = route.nearest(here + LOOK_AHEAD)
            bg, sure = V.background_shift(v, route.view(j))
            pt_count, pt_shift = route.compare(route.describe(v), route.points[j])
            with lock:
                state.update(vis_t=t_vis if count >= V.MIN_POINTS else None, count=count,
                             shift=bg, sure=sure, pt_shift=pt_shift, pt_count=pt_count,
                             image=image)
            time.sleep(0.05)

    held = {"keys": set(), "right": False}

    def press(action, data):
        if action == "key_down":
            r.send_inputs([r.key_event(VK[data])])
            held["keys"].add(data)
        elif action == "key_up":
            r.send_inputs([r.key_event(VK[data], up=True)])
            held["keys"].discard(data)
        elif action == "right_down":
            gx, gy, gw, gh = r.game_client_rect(game)
            r.move_mouse(gx + round(data[0] * gw), gy + round(data[1] * gh))
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
            held["right"] = True
        elif action == "right_up":
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
            held["right"] = False
        elif action == "move":
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, data[0], data[1])])

    def extra_turn(dx):
        """A small heading fix: inside a mouse-look drag, or as a short one."""
        own = not held["right"]
        if own:
            gx, gy, gw, gh = r.game_client_rect(game)
            r.move_mouse(gx + gw // 2, gy + int(gh * 0.62))
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
            time.sleep(0.03)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, int(dx), 0)])
        if own:
            time.sleep(0.03)
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])

    def release_all():
        for k in list(held["keys"]):
            r.send_inputs([r.key_event(VK[k], up=True)])
        held["keys"].clear()
        if held["right"]:
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
            held["right"] = False

    exp = V.Experience(folder)
    succeeded = False
    k = -2.14  # view px per mouse count (measured)
    step = 0.3 * 550 / abs(k)  # a look-around turn: about a third of the view

    def look_around(t_from, ahead, turns=12):
        """Turn step by step, find the direction that matches the route
        between t_from and t_from+ahead best, turn back to it. Returns
        (points, route time found)."""
        results = []
        for s in range(turns):
            extra_turn(step)
            time.sleep(0.4)
            route.lost = 0
            t_found, c, _ = route.locate(V.view_image(grab()), t_from, back=0.5, ahead=ahead)
            results.append((c, s, t_found))
        # Only directions that match the route here or a little ahead, and
        # clearly - never one leading back along the route.
        good = [x for x in results if x[0] >= 2 * V.MIN_POINTS and x[2] >= t_from - 0.5]
        if not good:  # nothing clear: face the way we were facing and report it
            return 0, t_from
        c, s, t_found = max(good)
        for _ in range(turns - 1 - s):
            extra_turn(-step)
            time.sleep(0.05)
        return c, t_found

    def fine_align(t):
        """Small turns until the far background lines up with the route at t."""
        for _ in range(6):
            bg, sure = V.background_shift(V.view_image(grab()), route.view(route.nearest(t)))
            if sure < 0.1 or abs(bg) <= 8 or abs(bg) > 250:
                return bg, sure
            extra_turn(np.clip(-0.8 * bg / k, -40, 40))
            time.sleep(0.25)
        return bg, sure

    try:
        # 0. Line up with the start of the route before replaying anything.
        route.lost = 0
        t0, c0, _ = route.locate(V.view_image(grab()), plan[0][0], back=0.5, ahead=1.5)
        if c0 < 3 * V.MIN_POINTS:
            c0, t0 = look_around(plan[0][0], 1.5)
            note(f"start: looked around, best {c0} points")
        bg, sure = fine_align(plan[0][0])
        note(f"start: lined up ({c0} points, background off by {bg:+.0f} px, sure {sure:.2f})")
        threading.Thread(target=vision, daemon=True).start()
        prev_view = None
        confirmed_end = False
        i = 0
        last = time.monotonic()
        rate = 1.0
        progress_t, progress_at = clock["t"], time.monotonic()
        next_check = 0.0
        shots = 0
        handed_over = False
        lost_since = time.monotonic()
        while clock["t"] < until:
            if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
                raise Stop("you pressed Esc")
            if user32.GetForegroundWindow() != game:
                raise Stop("the game isn't in front any more")
            if time.monotonic() - t_start > limit:
                raise Stop("time limit")
            now = time.monotonic()
            clock["t"] += (now - last) * rate
            last = now
            driving = clock["t"] >= VISION_FROM
            while i < len(plan) and plan[i][0] <= clock["t"]:
                a, d = plan[i][1], plan[i][2]
                # Once vision drives, only where W/S are held comes from the recording.
                if not driving or (a in ("key_down", "key_up") and d in ("W", "S")):
                    press(a, d)
                i += 1
            if driving and not handed_over:
                handed_over = True
                for key in ("A", "D"):
                    if key in held["keys"]:
                        press("key_up", key)
                if held["right"]:
                    press("right_up", None)
                press("right_down", (0.5, 0.62))  # mouse-look on, for steering
                note(f"route {clock['t']:.1f}s: vision takes over the steering")
            if now >= next_check:  # about 4 times a second: use what vision saw
                next_check = now + 0.25
                with lock:
                    vis_t, count, shift, sure, image = (state["vis_t"], state["count"],
                                                        state["shift"], state["sure"], state["image"])
                    pt_shift, pt_count = state["pt_shift"], state["pt_count"]
                if not driving:
                    rate = 1.0  # hall, corridor, doorway: your recorded walk alone
                    if vis_t is not None and count >= 2 * V.MIN_POINTS:
                        exp.add(image, vis_t, count)
                    progress_at = lost_since = now
                    prev_view = None
                    time.sleep(0.003)
                    continue
                if vis_t is not None and count >= 2 * V.MIN_POINTS:
                    err = vis_t - clock["t"]  # where vision says we are
                    rate = float(np.clip(1.0 + SYNC_GAIN * err, 0.0, MAX_RATE))
                    exp.add(image, vis_t, count)
                    lost_since = now
                    if vis_t >= until - 2:
                        confirmed_end = True
                else:
                    rate = 0.8  # unsure where we are: assume walking on, a bit slower
                # Steer: how far we're turned against the route a second ahead -
                # point matching and/or far background, whichever is sure.
                turns = []
                if pt_count >= V.MIN_POINTS and abs(pt_shift) < 250:
                    turns.append(pt_shift)
                if sure >= 0.12 and abs(shift) < 250:
                    turns.append(shift)
                if turns:
                    off = float(np.mean(turns))
                    if abs(off) > 6:
                        extra_turn(np.clip(-STEER_GAIN * off / k, -STEER_MAX, STEER_MAX))
                # Really not moving: the view hardly changes while W is held.
                v_now = V.view_image(image) if image is not None else None
                moving = True
                if v_now is not None and prev_view is not None:
                    same, moved = route.compare(route.describe(v_now), route.describe(prev_view))
                    moving = not (same > 120 and abs(moved) < 6)
                if moving or "W" not in held["keys"]:
                    progress_at = now
                if int(now * 2) != int((now - 0.25) * 2):
                    prev_view = v_now  # compare with the view about half a second ago
                walking = "W" in held["keys"]
                if walking and now - lost_since > LOST_SECONDS:
                    progress_at = 0  # not recognised for a while: stop and look around
                if walking and now - progress_at > STUCK_SECONDS:
                    note(f"{'LOST' if progress_at == 0 else 'STUCK'} at route {clock['t']:.1f}s"
                         " - looking around")
                    release_all()
                    c, t_found = look_around(clock["t"], 3.0)
                    note(f"  best: {c} points, route {t_found:.1f}s")
                    fine_align(t_found)
                    clock["t"] = max(clock["t"], t_found)
                    # restore what the replay holds at this point of the route
                    j = 0
                    keys, right = set(), False
                    while j < len(plan) and plan[j][0] <= clock["t"]:
                        a, d = plan[j][1], plan[j][2]
                        if a == "key_down":
                            keys.add(d)
                        elif a == "key_up":
                            keys.discard(d)
                        elif a == "right_down":
                            right = True
                        elif a == "right_up":
                            right = False
                        j += 1
                    i = j
                    for key in keys & {"W", "S"}:
                        press("key_down", key)
                    press("right_down", (0.5, 0.62))  # mouse-look on again for steering
                    progress_t, progress_at, last = clock["t"], time.monotonic(), time.monotonic()
                    lost_since = time.monotonic()
                if int(now - t_start) // 5 != shots and image is not None:
                    shots = int(now - t_start) // 5
                    note(f"route {clock['t']:6.1f}s  vision {vis_t if vis_t is None else round(vis_t, 1)}"
                         f"  points {count:3d}  rate {rate:.2f}  bg shift {shift:+.0f} ({sure:.2f})")
                    image.save(os.path.join(folder, f"follow_{shots:03d}.jpg"), quality=70)
            time.sleep(0.003)
        succeeded = confirmed_end
        note(f"replay reached route {until:g}s - " + ("vision confirmed it" if confirmed_end
                                                      else "NOT confirmed by vision"))
    except Stop as e:
        note(f"stopped: {e}")
    finally:
        state["stop"] = True
        release_all()
        grab().save(os.path.join(folder, "follow_end.jpg"), quality=75)
        saved = exp.finish(succeeded)
        note(f"feedback: {saved} pictures saved as a new experience"
             + ("" if succeeded else " (kept apart in failed_runs - not learned from)"))


if __name__ == "__main__":
    main()
