"""Replay a walk recorded with l2_recorder.py: the same W/A/S/D presses,
right-button mouse-look drags and mouse movements, at the same times.

    py -3.14 l2_replay.py <recording folder> [character name]

The character must be in front and standing where the recording started.
Stops at once (letting go of every key and button) if the game isn't in
front any more or you press Esc yourself. Needs admin rights (the game runs
as admin).
"""
import ctypes
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402  (input sending, game windows)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from l2_recorder import find_game  # noqa: E402

MOVE_KEYS = {"W", "A", "S", "D"}
VK = {"W": 0x57, "A": 0x41, "S": 0x53, "D": 0x44}
VK_ESCAPE = 0x1B


def load_plan(folder, absolute=False):
    """The walk as (time, action, data), from the first thing you did
    (absolute=True: times as in the recording)."""
    events = [json.loads(line) for line in open(os.path.join(folder, "events.jsonl"))]
    you = [e for e in events if e.get("by") == "you"]
    plan, held, right = [], set(), False
    for e in you:
        if e["type"] == "key" and e["key"] in MOVE_KEYS:
            k = e["key"]
            if e["action"] == "down" and k not in held:  # key repeats are ignored
                held.add(k)
                plan.append((e["t"], "key_down", k))
            elif e["action"] == "up" and k in held:
                held.discard(k)
                plan.append((e["t"], "key_up", k))
        elif e["type"] == "mouse" and e["button"] == "right":
            if e["action"] == "down" and not right:
                right = True
                plan.append((e["t"], "right_down", (e["x"], e["y"])))
            elif e["action"] == "up" and right:
                right = False
                plan.append((e["t"], "right_up", None))
        elif e["type"] == "move" and right:  # mouse-look: only while the right button is down
            plan.append((e["t"], "move", (e["dx"], e["dy"])))
    end = max((e["t"] for e in events), default=0)
    for k in held:
        plan.append((end, "key_up", k))
    if right:
        plan.append((end, "right_up", None))
    if not plan:
        return []
    t0 = 0.0 if absolute else plan[0][0]
    return [(t - t0, action, data) for t, action, data in plan]


def main():
    folder = sys.argv[1]
    name = sys.argv[2] if len(sys.argv) > 2 else "Thyme"
    log = open(os.path.join(folder, "replay_log.txt"), "w", buffering=1)
    game = find_game(name)
    user32 = ctypes.windll.user32
    if not game or user32.GetForegroundWindow() != game:
        print(f"{name} isn't in front - nothing replayed.", file=log)
        return 1
    plan = load_plan(folder)
    print(f"replaying {len(plan)} actions over {plan[-1][0]:.1f} s", file=log)
    held, right = set(), False
    start = time.perf_counter()
    stopped = None
    try:
        for t, action, data in plan:
            r.wait_until(start + t)
            if user32.GetForegroundWindow() != game:
                stopped = "the game isn't in front any more"
                break
            if user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
                stopped = "you pressed Esc"
                break
            if action == "key_down":
                r.send_inputs([r.key_event(VK[data])])
                held.add(data)
            elif action == "key_up":
                r.send_inputs([r.key_event(VK[data], up=True)])
                held.discard(data)
            elif action == "right_down":
                gx, gy, gw, gh = r.game_client_rect(game)
                r.move_mouse(gx + round(data[0] * gw), gy + round(data[1] * gh))
                r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
                right = True
            elif action == "right_up":
                r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
                right = False
            elif action == "move":
                r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, data[0], data[1])])
    finally:
        for k in held:  # never leave a key or the button pressed
            r.send_inputs([r.key_event(VK[k], up=True)])
        if right:
            r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
    took = time.perf_counter() - start
    print(f"stopped after {took:.1f} s: {stopped}" if stopped else f"done in {took:.1f} s", file=log)
    w, h, b = r.capture_scaled(0, 0, 1920, 1080, 960, 540)
    open(os.path.join(folder, "replay_end.jpg"), "wb").write(r.encode_jpeg(w, h, b, 80))
    return 0


if __name__ == "__main__":
    sys.exit(main())
