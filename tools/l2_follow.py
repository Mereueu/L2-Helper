"""Walk a recorded route: replay your recorded walk, kept in step by vision.

    py -3.14 l2_follow.py <route recording> <until route seconds> [character] [walk from]

    py -3.14 l2_follow.py <route recording> <until> [character] [walk from] [start from]

(pictures-only recordings: walk from = the route second where walking starts;
start from = where along the route the character stands now.)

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
import json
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
import l2_place as P  # noqa: E402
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
# Place recognition (DINOv2, l2_place): where along the route, searched only
# a little behind and ahead of the clock (look-alike rooms elsewhere on the
# route can't win). Similarity at least PLACE_MIN = recognised;
# PLACE_SURE = sure enough to learn from (feedback loop).
PLACE_BACK, PLACE_AHEAD = 2.0, 4.0
PLACE_MIN = 0.85
PLACE_SURE = 0.93
# Network turn measure (l2_place) trusted from this sureness: live views from
# another spot give a steady reading at about 0.02-0.03.
TURN_SURE = 0.015
LATERAL_GAIN = 0.5  # how strongly being beside the path bends the steering back to it
# Blocked (a post, a wall, a monster): step sideways with A/D to the side the
# path is on, then walk on; again blocked there: the other side, longer.
SIDESTEP_SECONDS = 0.6
SIDESTEP_TRIES = 3  # then look around instead
STILL_CHANGE = 3.0  # mean grey-level change in half a second below this = not moving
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
    # Parts of the recording that aren't walking (a 360 on the spot, waiting):
    # route_skips.json = [[from, to], ...] route seconds - the clock jumps over them.
    skips_path = os.path.join(folder, "route_skips.json")
    skips = json.load(open(skips_path)) if os.path.exists(skips_path) else []
    place = P.PlaceRoute(folder)
    note(f"place recognition ready ({place.model.device})")
    plan = [p for p in load_plan(folder, absolute=True) if p[0] <= until + 1]
    vision_from = VISION_FROM
    auto_start = False
    if not plan:
        # A pictures-only route (no keys recorded): hold W from walk_from on
        # and let vision steer from the very start.
        walk_from = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0
        # start from: where along the route the character stands now (default: its start).
        # "auto": recognise where along the route the character stands now.
        auto_start = len(sys.argv) > 5 and sys.argv[5] == "auto"
        start_at = float(sys.argv[5]) if len(sys.argv) > 5 and not auto_start else 0.0
        plan = [(start_at, "wait", None), (max(walk_from, start_at), "key_down", "W"),
                (until, "key_up", "W")]
        vision_from = 0.0
        if auto_start:
            note("start from: auto (recognised once the game is in front)")
        note(f"pictures-only route: from {start_at:g}s, W from {plan[1][0]:g}s,"
             " vision steers throughout")
    if game and user32.GetForegroundWindow() != game:
        r.switch_to_game(game)  # bring the game to the front ourselves
    wait_until = time.monotonic() + 300  # else time to click into the game
    while game and user32.GetForegroundWindow() != game and time.monotonic() < wait_until:
        time.sleep(0.2)
    time.sleep(1.0)  # let the game settle in front before the first picture
    if not game or user32.GetForegroundWindow() != game:
        note(f"{name} isn't in front - nothing done.")
        return
    # The game runs as admin: Windows silently drops keys and mouse sent to it
    # from a program that isn't.
    if not ctypes.windll.shell32.IsUserAnAdmin():
        note("not running as administrator - the game would ignore the keys. Nothing done.")
        print("Run this as administrator: the game ignores keys from a normal program.")
        return
    limit = until - plan[0][0] + 120

    state = {"vis_t": None, "count": 0, "shift": 0.0, "sure": 0.0, "pt_shift": 0.0,
             "pt_count": 0, "place_sim": 0.0, "turn": 0.0, "turn_sure": 0.0,
             "near": 0.0, "near_sure": 0.0,
             "image": None, "stop": False}
    lock = threading.Lock()
    clock = {"t": plan[0][0]}  # route time the replay is at

    def grab():
        gx, gy, gw, gh = r.game_client_rect(game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, 960, 540)
        return Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB")

    if auto_start:
        # Where along the whole route does this view fit best? (Look-around
        # pictures count as the spot where you stood looking around.)
        t_here, sim, _ = place.locate(grab())
        for a, b in skips:
            if a <= t_here < b:
                t_here = b
        plan = [(t_here, "wait", None), (t_here, "key_down", "W"), (until, "key_up", "W")]
        clock["t"] = t_here
        note(f"start from: recognised route {t_here:.1f}s (place similarity {sim:.3f})")

    def vision():
        """Background: where along the route are we, and how far turned off it."""
        while not state["stop"]:
            image = grab()
            v = V.view_image(image)
            t_now = clock["t"]
            t_vis, count, _ = route.locate(v, t_now)
            t_pl, sim, _ = place.locate(image, t_now, PLACE_BACK, PLACE_AHEAD)
            # Exact points when there are enough, else place recognition.
            if count >= V.MIN_POINTS:
                found = t_vis
            elif sim >= PLACE_MIN:
                found = t_pl
            else:
                found = None
            for a, b in skips:  # a look-around picture: we're in that room
                if found is not None and a <= found < b:
                    found = b
            here = found if found is not None else t_now
            # Where we should be heading: the route about a second ahead.
            j = route.nearest(here + LOOK_AHEAD)
            bg, sure = V.background_shift(v, route.view(j))
            pt_count, pt_shift = route.compare(route.describe(v), route.points[j])
            target = Image.open(route.files[j])
            turn, turn_sure = place.model.turn(image, target)
            near, near_sure = place.model.turn(image, target, rows=P.NEAR_ROWS)
            with lock:
                state.update(vis_t=found, count=count, place_sim=sim,
                             turn=turn, turn_sure=turn_sure, near=near, near_sure=near_sure,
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
    first_lost = {"t": None}  # route time where it first lost the route
    succeeded = False
    k = -2.14  # view px per mouse count (measured)
    step = 0.3 * 550 / abs(k)  # a look-around turn: about a third of the view

    def look_around(t_from, ahead, sides=6):
        """Turn step by step to both sides, nearest directions first (straight,
        right 1, left 1, right 2, left 2 ... all the way round), find the
        direction that matches the route between t_from and t_from+ahead best
        and face it. Stops early on a clear match. Returns (points, route time
        found)."""
        order = [0] + [o for n in range(1, sides + 1) for o in (n, -n)]
        at, results = 0, []

        def turn_to(target):
            nonlocal at
            for _ in range(abs(target - at)):
                extra_turn(step if target > at else -step)
                time.sleep(0.05)
            at = target

        for o in order:
            turn_to(o)
            time.sleep(0.35)
            image = grab()
            route.lost = 0
            t_found, c, _ = route.locate(V.view_image(image), t_from, back=0.5, ahead=ahead)
            # Clear exact match here or a little ahead (never back along the route): take it.
            if c >= 3 * V.MIN_POINTS and t_found >= t_from - 0.5:
                return c, t_found
            # Otherwise: how much this direction looks like the route here or a
            # little ahead (place recognition - graded, works in look-alike rooms).
            t_pl, sim, _ = place.locate(image, t_from, back=0.5, ahead=ahead)
            results.append((sim, -abs(o), o, t_pl, c))
        sim, _, o, t_found, c = max(results)  # most alike; on a tie the smaller turn
        if sim < PLACE_MIN:  # nothing alike: face the way we were facing and report it
            turn_to(0)
            return 0, t_from
        turn_to(o)
        note(f"  looked around: best direction {o:+d} steps, place similarity {sim:.3f}")
        return max(c, 2 * V.MIN_POINTS), t_found

    def fine_align(t):
        """Small turns until the far background lines up with the route at t."""
        target = Image.open(route.files[route.nearest(t)])
        for _ in range(6):
            image = grab()
            bg, sure = place.model.turn(image, target)
            if sure < TURN_SURE:  # the network isn't sure: the far background
                bg, sure = V.background_shift(V.view_image(image), route.view(route.nearest(t)))
                if sure < 0.1:
                    return bg, sure
            if abs(bg) <= 8 or abs(bg) > 250:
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
        walk_start = time.monotonic()  # the time limit counts from here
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
        stuck = {"tries": 0, "t": -100.0}  # sidesteps tried at this spot of the route
        while clock["t"] < until:
            if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
                raise Stop("you pressed Esc")
            if user32.GetForegroundWindow() != game:
                raise Stop("the game isn't in front any more")
            if time.monotonic() - walk_start > limit:
                raise Stop("time limit")
            now = time.monotonic()
            clock["t"] += (now - last) * rate
            last = now
            for a, b in skips:
                if a <= clock["t"] < b:
                    note(f"route {clock['t']:.1f}s: skipping to {b:g}s (not walking there)")
                    clock["t"] = b
                    # After a look-around you walked on in a new direction: stop,
                    # face where the route goes from here, walk on.
                    walking_before = "W" in held["keys"]
                    release_all()
                    c, t_found = look_around(b + 0.5, 2.0)
                    bg, _ = fine_align(b + LOOK_AHEAD)
                    note(f"  facing the route at {b:g}s ({c} points, {bg:+.0f} px off)")
                    if walking_before:
                        press("key_down", "W")
                    press("right_down", (0.5, 0.62))  # mouse-look on again for steering
                    now = last = progress_at = lost_since = time.monotonic()
                    prev_view = None
            driving = clock["t"] >= vision_from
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
                    place_sim = state["place_sim"]
                    turn, turn_sure = state["turn"], state["turn_sure"]
                    near, near_sure = state["near"], state["near_sure"]
                # Beside the path: the nearby scene (posts, edges) sits further
                # left/right than the far scenery does (positive: we're left of
                # the path - the path is to the right).
                lateral = (near - turn) if min(turn_sure, near_sure) >= TURN_SURE else 0.0
                # Learn from views we're sure of: many exact points, or a very
                # close place match.
                sure_points = max(count, 2 * V.MIN_POINTS if place_sim >= PLACE_SURE else 0)
                if not driving:
                    rate = 1.0  # hall, corridor, doorway: your recorded walk alone
                    if vis_t is not None and count >= 2 * V.MIN_POINTS:
                        exp.add(image, vis_t, count)
                    progress_at = lost_since = now
                    prev_view = None
                    time.sleep(0.003)
                    continue
                if vis_t is not None and (count >= 2 * V.MIN_POINTS or place_sim >= PLACE_MIN):
                    err = vis_t - clock["t"]  # where vision says we are
                    rate = float(np.clip(1.0 + SYNC_GAIN * err, 0.0, MAX_RATE))
                    exp.add(image, vis_t, sure_points)
                    lost_since = now
                    if vis_t >= until - 2:
                        confirmed_end = True
                else:
                    rate = 0.8  # unsure where we are: assume walking on, a bit slower
                if "W" not in held["keys"]:
                    # Standing (before walking starts): the clock just runs, or it
                    # would wait for a walk that only starts when it gets there.
                    rate = 1.0
                # Steer: how far we're turned against the route a second ahead -
                # point matching and/or far background, whichever is sure.
                turns = []
                if turn_sure >= TURN_SURE:  # the network's view of the far scenery first,
                    turns.append(turn + LATERAL_GAIN * lateral)  # bent back towards the path
                else:
                    if pt_count >= V.MIN_POINTS and abs(pt_shift) < 250:
                        turns.append(pt_shift)
                    if sure >= 0.12 and abs(shift) < 250:
                        turns.append(shift)
                if turns:
                    off = float(np.mean(turns))
                    if abs(off) > 6:
                        extra_turn(np.clip(-STEER_GAIN * off / k, -STEER_MAX, STEER_MAX))
                # Really not moving: the picture hardly changes while W is held
                # (works in dark places too, where there are few points to match).
                v_now = V.view_image(image) if image is not None else None
                moving = True
                if v_now is not None and prev_view is not None:
                    change = float(np.abs(np.asarray(v_now, np.float32)
                                          - np.asarray(prev_view, np.float32)).mean())
                    moving = change >= STILL_CHANGE
                if moving or "W" not in held["keys"]:
                    progress_at = now
                if int(now * 2) != int((now - 0.25) * 2):
                    prev_view = v_now  # compare with the view about half a second ago
                walking = "W" in held["keys"]
                blocked = walking and now - progress_at > STUCK_SECONDS
                if walking and now - lost_since > LOST_SECONDS and not blocked:
                    progress_at = 0  # not recognised for a while: stop and look around
                # (blocked comes first: step aside with A/D, even when also lost)
                if walking and now - progress_at > STUCK_SECONDS and progress_at != 0:
                    # Blocked: step sideways (A/D) towards the path, then walk on.
                    tries = stuck["tries"] + 1 if abs(clock["t"] - stuck["t"]) < 3.0 else 0
                    stuck.update(tries=tries, t=clock["t"])
                    if tries < SIDESTEP_TRIES:
                        side = "D" if lateral > 0 else "A"  # the side the path is on
                        if tries % 2 == 1:
                            side = "A" if side == "D" else "D"  # that didn't free us: the other side
                        seconds = SIDESTEP_SECONDS * (1 + tries)
                        note(f"BLOCKED at route {clock['t']:.1f}s - stepping "
                             f"{'right' if side == 'D' else 'left'} for {seconds:.1f}s"
                             f" (beside the path by {lateral:+.0f} px)")
                        press("key_up", "W")
                        press("key_down", "S")  # off the obstacle first
                        time.sleep(0.3)
                        press("key_up", "S")
                        press("key_down", side)
                        time.sleep(seconds)
                        press("key_up", side)
                        press("key_down", "W")
                        progress_at = last = time.monotonic()
                        prev_view = None
                        continue
                if walking and now - progress_at > STUCK_SECONDS:
                    note(f"{'LOST' if progress_at == 0 else 'STUCK'} at route {clock['t']:.1f}s"
                         " - looking around")
                    if first_lost["t"] is None:
                        first_lost["t"] = clock["t"]  # tracked reliably up to here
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
                         f"  points {count:3d}  place {place_sim:.3f}  rate {rate:.2f}"
                         f"  turn {turn:+.0f} ({turn_sure:.2f})  beside {lateral:+.0f}"
                         f"  bg shift {shift:+.0f} ({sure:.2f})")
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
        good_until = first_lost["t"] if first_lost["t"] is not None else clock["t"]
        saved = exp.finish(succeeded, good_until)
        note(f"feedback: {saved} pictures learned"
             + ("" if succeeded else f" (from before route {good_until:.1f}s, where it first"
                " lost the route; the rest kept apart in failed_runs)"))


if __name__ == "__main__":
    main()
