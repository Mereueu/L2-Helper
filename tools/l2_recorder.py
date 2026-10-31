"""Record what one Lineage II character does, to learn a path from it.

    py -3.14 l2_recorder.py <character name> [max minutes] [--frames-only]

Saves to Capture\\recordings\\<name>_<date-time>\\:
  frames\\NNNNN.jpg   the game screen (960 wide), FRAME_SECONDS apart
  events.jsonl       one line per event: {"t": seconds, "type": ...}
                     key down/up (vk, key name), mouse down/up (button,
                     x/y in the game picture, 0..1), move (raw mouse
                     movement dx/dy added up over 20 ms), frame (number)
Stops when the file STOP is created in that folder (or after max minutes).
Needs admin rights (the game runs as admin) to see clicks and keys in it.
"""
import ctypes
import json
import os
import re
import sys
import threading
import time
from ctypes import wintypes as wt

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402  (screen capture, JPEG, game windows)

FRAME_SECONDS = 0.0  # 0 = as many pictures a second as the PC manages (about 25)
FRAME_WIDTH = 960

user32 = ctypes.WinDLL("user32", use_last_error=True)
kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
WH_KEYBOARD_LL, WH_MOUSE_LL = 13, 14
HOOKPROC = ctypes.WINFUNCTYPE(ctypes.c_ssize_t, ctypes.c_int, wt.WPARAM, wt.LPARAM)
user32.SetWindowsHookExW.argtypes = [ctypes.c_int, HOOKPROC, wt.HINSTANCE, wt.DWORD]
user32.SetWindowsHookExW.restype = wt.HHOOK
user32.CallNextHookEx.argtypes = [wt.HHOOK, ctypes.c_int, wt.WPARAM, wt.LPARAM]
user32.CallNextHookEx.restype = ctypes.c_ssize_t
user32.GetForegroundWindow.restype = wt.HWND
user32.GetKeyNameTextW.argtypes = [wt.LONG, wt.LPWSTR, ctypes.c_int]


class KBDLL(ctypes.Structure):
    _fields_ = [("vkCode", wt.DWORD), ("scanCode", wt.DWORD), ("flags", wt.DWORD),
                ("time", wt.DWORD), ("dwExtraInfo", ctypes.c_size_t)]


class MSLL(ctypes.Structure):
    _fields_ = [("pt", wt.POINT), ("mouseData", wt.DWORD), ("flags", wt.DWORD),
                ("time", wt.DWORD), ("dwExtraInfo", ctypes.c_size_t)]


class RAWINPUTDEVICE(ctypes.Structure):
    _fields_ = [("usUsagePage", wt.USHORT), ("usUsage", wt.USHORT),
                ("dwFlags", wt.DWORD), ("hwndTarget", wt.HWND)]


class RAWINPUTHEADER(ctypes.Structure):
    _fields_ = [("dwType", wt.DWORD), ("dwSize", wt.DWORD),
                ("hDevice", wt.HANDLE), ("wParam", wt.WPARAM)]


class RAWMOUSE(ctypes.Structure):
    _fields_ = [("usFlags", wt.USHORT), ("usButtonFlags", wt.USHORT),
                ("usButtonData", wt.USHORT), ("ulRawButtons", wt.ULONG),
                ("lLastX", wt.LONG), ("lLastY", wt.LONG), ("ulExtraInformation", wt.ULONG)]


class RAWINPUT(ctypes.Structure):
    _fields_ = [("header", RAWINPUTHEADER), ("mouse", RAWMOUSE)]


WNDPROC = ctypes.WINFUNCTYPE(ctypes.c_ssize_t, wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM)


class WNDCLASSW(ctypes.Structure):
    _fields_ = [("style", wt.UINT), ("lpfnWndProc", WNDPROC), ("cbClsExtra", ctypes.c_int),
                ("cbWndExtra", ctypes.c_int), ("hInstance", wt.HINSTANCE), ("hIcon", wt.HICON),
                ("hCursor", wt.HANDLE), ("hbrBackground", wt.HBRUSH),
                ("lpszMenuName", wt.LPCWSTR), ("lpszClassName", wt.LPCWSTR)]


user32.DefWindowProcW.argtypes = [wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM]
user32.DefWindowProcW.restype = ctypes.c_ssize_t
user32.CreateWindowExW.argtypes = [wt.DWORD, wt.LPCWSTR, wt.LPCWSTR, wt.DWORD, ctypes.c_int,
                                   ctypes.c_int, ctypes.c_int, ctypes.c_int, wt.HWND,
                                   wt.HMENU, wt.HINSTANCE, ctypes.c_void_p]
user32.CreateWindowExW.restype = wt.HWND
user32.GetRawInputData.argtypes = [wt.HANDLE, wt.UINT, ctypes.c_void_p,
                                   ctypes.POINTER(wt.UINT), wt.UINT]
user32.RegisterRawInputDevices.argtypes = [ctypes.POINTER(RAWINPUTDEVICE), wt.UINT, wt.UINT]
WM_INPUT, RID_INPUT, RIDEV_INPUTSINK = 0x00FF, 0x10000003, 0x00000100
MOVE_SLICE = 0.02  # mouse movement is added up and logged every 20 ms

MOUSE = {0x201: ("left", "down"), 0x202: ("left", "up"), 0x204: ("right", "down"),
         0x205: ("right", "up"), 0x207: ("middle", "down"), 0x208: ("middle", "up"),
         0x20A: ("wheel", "turn")}


def find_game(name):
    try:
        names = json.load(open(r.CHARACTER_NAMES_PATH, encoding="utf-8"))
    except (OSError, ValueError):
        names = {}
    for hwnd_text, entry in names.items():
        # In Dethrone the game adds a server tag: "Thyme_12".
        known = re.sub(r"_\d+$", "", entry.get("name", "").strip(",. "))
        if known == name and int(hwnd_text) in r.game_windows():
            return int(hwnd_text)
    return None


def main():
    # --frames-only: only pictures of the route - no keys, clicks or mouse.
    frames_only = "--frames-only" in sys.argv
    args = [a for a in sys.argv[1:] if a != "--frames-only"]
    name = args[0] if args else "Thyme"
    minutes = float(args[1]) if len(args) > 1 else 30
    game = find_game(name)
    if not game:
        print(f"No open game window is known as {name}.")
        return 1
    folder = os.path.join(r.CAPTURE_DIR, "recordings",
                          f"{name}_{time.strftime('%Y-%m-%d_%H-%M-%S')}")
    os.makedirs(os.path.join(folder, "frames"))
    events = open(os.path.join(folder, "events.jsonl"), "w", encoding="utf-8")
    lock = threading.Lock()
    start = time.monotonic()
    stop = threading.Event()

    def log(**event):
        event["t"] = round(time.monotonic() - start, 3)
        with lock:
            events.write(json.dumps(event) + "\n")
            events.flush()

    print(f"Recording {name} (window {game}) into {folder}", flush=True)
    log(type="start", name=name, window=game, rect=r.game_client_rect(game))

    # Clicks and keys, while this character's game is in front.
    def on_key(code, wparam, lparam):
        if code == 0 and user32.GetForegroundWindow() == game:
            k = ctypes.cast(lparam, ctypes.POINTER(KBDLL)).contents
            buf = ctypes.create_unicode_buffer(32)
            user32.GetKeyNameTextW((k.scanCode << 16) | ((k.flags & 1) << 24), buf, 32)
            log(type="key", action="up" if wparam in (0x101, 0x105) else "down",
                vk=k.vkCode, key=buf.value,
                by="program" if k.flags & 0x10 else "you")  # LLKHF_INJECTED: Spam etc.
        return user32.CallNextHookEx(None, code, wparam, lparam)

    def on_mouse(code, wparam, lparam):
        if code == 0 and wparam in MOUSE and user32.GetForegroundWindow() == game:
            m = ctypes.cast(lparam, ctypes.POINTER(MSLL)).contents
            gx, gy, gw, gh = r.game_client_rect(game)
            button, action = MOUSE[wparam]
            event = dict(type="mouse", button=button, action=action,
                         x=round((m.pt.x - gx) / gw, 4), y=round((m.pt.y - gy) / gh, 4),
                         by="program" if m.flags & 0x1 else "you")  # LLMHF_INJECTED
            if button == "wheel":
                event["delta"] = ctypes.c_short(m.mouseData >> 16).value
            log(**event)
        return user32.CallNextHookEx(None, code, wparam, lparam)

    key_proc, mouse_proc = HOOKPROC(on_key), HOOKPROC(on_mouse)

    # The mouse's own movement (raw input): how far it was really moved, even
    # while the game hides the cursor and keeps putting it back (mouse-look).
    moved = {"you": [0, 0], "program": [0, 0]}

    def on_window(hwnd, msg, wparam, lparam):
        if msg == WM_INPUT:
            raw = RAWINPUT()
            size = wt.UINT(ctypes.sizeof(raw))
            if user32.GetRawInputData(lparam, RID_INPUT, ctypes.byref(raw), ctypes.byref(size),
                                      ctypes.sizeof(RAWINPUTHEADER)) > 0 and raw.header.dwType == 0:
                if not (raw.mouse.usFlags & 1) and user32.GetForegroundWindow() == game:
                    who = "program" if not raw.header.hDevice else "you"  # SendInput has no device
                    moved[who][0] += raw.mouse.lLastX
                    moved[who][1] += raw.mouse.lLastY
        return user32.DefWindowProcW(hwnd, msg, wparam, lparam)

    window_proc = WNDPROC(on_window)

    def hooks():
        k = user32.SetWindowsHookExW(WH_KEYBOARD_LL, key_proc, None, 0)
        m = user32.SetWindowsHookExW(WH_MOUSE_LL, mouse_proc, None, 0)
        wc = WNDCLASSW(lpfnWndProc=window_proc, lpszClassName="L2RecorderRaw")
        user32.RegisterClassW(ctypes.byref(wc))
        sink = user32.CreateWindowExW(0, "L2RecorderRaw", "", 0, 0, 0, 0, 0,
                                      wt.HWND(-3), None, None, None)  # HWND_MESSAGE
        device = RAWINPUTDEVICE(1, 2, RIDEV_INPUTSINK, sink)  # mouse, even when not in front
        if not user32.RegisterRawInputDevices(ctypes.byref(device), 1, ctypes.sizeof(device)):
            print("Raw mouse input not available - mouse movement won't be recorded.", flush=True)
        msg = wt.MSG()
        next_slice = time.monotonic() + MOVE_SLICE
        while not stop.is_set():
            # Hooks and raw input need this thread to keep handling messages.
            while user32.PeekMessageW(ctypes.byref(msg), None, 0, 0, 1):
                user32.TranslateMessage(ctypes.byref(msg))
                user32.DispatchMessageW(ctypes.byref(msg))
            if time.monotonic() >= next_slice:
                next_slice += MOVE_SLICE
                for who, (dx, dy) in moved.items():
                    if dx or dy:
                        log(type="move", dx=dx, dy=dy, by=who)
                        moved[who] = [0, 0]
            time.sleep(0.002)
        user32.UnhookWindowsHookEx(k)
        user32.UnhookWindowsHookEx(m)

    if not frames_only:
        threading.Thread(target=hooks, daemon=True).start()

    # Pictures of the game screen while it's in front (Windows
    # can't picture a game in the background).
    n = 0
    stop_file = os.path.join(folder, "STOP")
    while time.monotonic() - start < minutes * 60 and not os.path.exists(stop_file):
        tick = time.monotonic()
        front = user32.GetForegroundWindow() == game
        if front:
            gx, gy, gw, gh = r.game_client_rect(game)
            fh = round(gh * FRAME_WIDTH / gw)
            frame = r.encode_jpeg(*r.capture_scaled(gx, gy, gw, gh, FRAME_WIDTH, fh), quality=75)
            open(os.path.join(folder, "frames", f"{n:05d}.jpg"), "wb").write(frame)
            log(type="frame", n=n)
            n += 1
        time.sleep(max(0.0, FRAME_SECONDS - (time.monotonic() - tick)))
    stop.set()
    seconds = time.monotonic() - start
    log(type="stop", frames=n)
    events.close()
    print(f"Stopped: {n} frames in {seconds:.0f} s ({n / max(seconds, 1):.1f} a second).", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
