"""Click at random points on the primary screen once per second.

Press { (or the overlay's Start button) to start clicking, press { again to
pause. Works from any window. Moving the mouse into any screen corner also
pauses. Quit with the overlay's Quit button or Ctrl+C in the terminal.

An always-on-top overlay menu (see Overlay) shows the clicker state, click
count, current target, screenshot age and admin status. Drag its title bar
to move it; the clicker never clicks on it.

A second background thread saves a screenshot of the primary screen to
screenshot.png once per second, overwriting the previous one.

The current target (name and id) is read straight from the game's memory
by target_memory_loop; the latest target name is current_target.get().
Windows OCR is still used elsewhere (A. Ress accept dialogs, name scans) and
needs:
    py -3.14 -m pip install winrt-runtime winrt-Windows.Media.Ocr
        winrt-Windows.Graphics.Imaging winrt-Windows.Storage.Streams
        winrt-Windows.Foundation winrt-Windows.Foundation.Collections
        winrt-Windows.Globalization

The background loops run in threads (see start_background); the main
thread runs the overlay window.
"""

import asyncio
import base64
import collections
import ctypes
import datetime
import hashlib
import hmac
import json
import winreg
import ctypes.wintypes as wt
import difflib
import math
import os
import random
import re
import struct
import subprocess
import sys
import threading
import time
import tkinter as tk
import traceback
import zlib

INTERVAL_SECONDS = 1.0
POLL_SECONDS = 0.02
CORNER_MARGIN = 5  # pixels from a corner that count as "in the corner"

SCREENSHOT_INTERVAL_SECONDS = 1.0
# Where the log, screenshots and saved names go: next to the script, or next
# to the .exe when built with PyInstaller (which runs from a temporary folder).
SCRIPT_DIR = os.path.dirname(os.path.abspath(
    sys.executable if getattr(sys, "frozen", False) else __file__))
# License: a key is made for one PC (its Machine ID) and has its expiry date
# inside, signed with this secret - keygen.py makes keys with the same secret.
LICENSE_PATH = os.path.join(SCRIPT_DIR, "license.key")
LICENSE_SECRET_FILE = "license_secret.txt"  # 64 hex digits; never shared or uploaded


def _load_license_secret():
    """The secret is kept out of the code: in license_secret.txt next to this
    file, or built into the .exe (PyInstaller --add-data, see build_exe.ps1)."""
    places = [getattr(sys, "_MEIPASS", None), SCRIPT_DIR,
              os.path.dirname(os.path.abspath(__file__))]
    for folder in places:
        path = os.path.join(folder, LICENSE_SECRET_FILE) if folder else None
        if path and os.path.isfile(path):
            with open(path, encoding="ascii") as f:
                return bytes.fromhex(f.read().strip())
    raise SystemExit(f"{LICENSE_SECRET_FILE} is missing - it holds the license secret "
                     "and must be next to the program (it's not in the repository).")


LICENSE_SECRET = _load_license_secret()
LICENSE_EPOCH = datetime.date(2026, 1, 1)  # expiry is stored as days after this

CAPTURE_DIR = os.path.join(SCRIPT_DIR, "Capture")  # all saved .png pictures go here
os.makedirs(CAPTURE_DIR, exist_ok=True)
SCREENSHOT_PATH = os.path.join(CAPTURE_DIR, "screenshot.png")

# Names edited with the overlay's EDIT CP button: one line per position.
CP_NAMES_PATH = os.path.join(SCRIPT_DIR, "cp_names.txt")
CP_NAME_SLOTS = 6
SRCCOPY = 0x00CC0020
CAPTUREBLT = 0x40000000  # include layered (e.g. transparent) windows
DIB_RGB_COLORS = 0
BI_RGB = 0
COLORONCOLOR = 3  # StretchBlt mode: plain pixel-repeat enlarging

# Target window at the top middle of the game screen (x, y, width, height),
# for a 1920x1080 screen. Stops just left of the window's close "X".
TARGET_REGION = (865, 0, 180, 85)
# The game keeps its windows the same pixel size at every resolution and pins
# them to an edge or the middle of the screen. So the regions in this file are
# measured on 1920x1080 and moved to the same place on the game window's real
# size: an anchor says what each one is pinned to, horizontally and vertically
# ("start" = left/top edge, "middle", "end" = right/bottom edge).
REFERENCE_SIZE = (1920, 1080)
TARGET_ANCHOR = ("middle", "start")  # top middle
TARGET_OCR_SCALE = 3  # small game text reads much better enlarged
TARGET_OCR_INTERVAL_SECONDS = 1.0
TARGET_OCR_LANGUAGE = "en-US"

# Game interface panels the clicker must not click (x, y, width, height),
# for a 1920x1080 screen with the current interface layout. Random clicks
# only land in the game world outside these rectangles.
CLICK_EXCLUDED_REGIONS = [
    (0, 0, 410, 90),        # character status (HP/MP) and buff icons, top left
    (855, 0, 215, 90),      # target window, top middle
    (1075, 0, 135, 25),     # small icon bar right of the target window
    (0, 180, 405, 845),     # chat window, left side
    (1645, 15, 250, 230),   # minimap, top right
    (1860, 0, 60, 760),     # menu button column, right edge
    (1600, 370, 265, 75),   # quest notification, right side
    (695, 820, 545, 235),   # skill bar, bottom middle
    (1265, 840, 255, 220),  # auto-use supplies / auto next target panel
    (1545, 995, 375, 60),   # menu buttons, bottom right
    (1835, 935, 85, 60),    # small buttons above the bottom-right menu
    (0, 1045, 1920, 35),    # EXP / status bar, bottom edge
]

OVERLAY_POSITION = (420, 95)  # top-left corner of the overlay menu on screen
OVERLAY_ALPHA = 0.9  # 1.0 = fully opaque
OVERLAY_CLICK_MARGIN = 10  # keep clicks this many pixels away from the overlay
OVERLAY_REFRESH_MS = 200
OVERLAY_SCALE = 1.0  # size of the overlay's text and spacing (1.0 = original size)
# Every overlay window has a resize grip in a bottom corner; the sizes you pick
# are saved here and used again at the next start.
LAYOUT_PATH = os.path.join(SCRIPT_DIR, "overlay_layout.json")
OVERLAY_SCALE_RANGE = (0.75, 2.0)  # smallest and largest size the grip allows
INSTANCE_PREVIEW_WIDTH_RANGE = (120, 640)  # px, for the MULTIBAR previews

# Text typed into the game by the INVITE CP / INVITE CQ overlay buttons.
# "lines" are typed as written. "line_per_cp_name" is typed once for every
# filled EDIT CP position (empty positions are skipped), with {name}
# replaced by that position's name.
# For each line: Enter opens the chat box (if INVITE_OPEN_CHAT_WITH_ENTER),
# the line is typed, and Enter sends it (if INVITE_PRESS_ENTER), with
# delay_seconds between lines. Clicking pauses while a message is typed.
INVITE_MESSAGES = {
    "CP": {"line_per_cp_name": "/invite {name}", "delay_seconds": 5.0},
    "CQ": {"lines": [], "delay_seconds": 1.0},
}
INVITE_OPEN_CHAT_WITH_ENTER = True
INVITE_CHAT_OPEN_DELAY_SECONDS = 1.0  # give the chat box time to open
INVITE_PRESS_ENTER = True
INVITE_KEY_DELAY_SECONDS = 0.02  # pause between key events while typing

# SPAM overlay button: while on, presses these keys in order, over and over,
# with SPAM_INTERVAL_SECONDS between presses. Keys only go to the window
# that was in front when SPAM was turned on (normally the game).
# SPAMEDIT changes both and saves them to SPAM_SETTINGS_PATH; these are the defaults.
SPAM_KEYS = "1234567890"
SPAM_INTERVAL_SECONDS = 0.05  # 20 keys a second (0.2 ms flooded the game)
SPAM_SETTINGS_PATH = os.path.join(SCRIPT_DIR, "spam_settings.json")
SPAM_MIN_INTERVAL_MS, SPAM_MAX_INTERVAL_MS = 10, 5000  # what SPAMEDIT accepts
MIRROR_SETTINGS_PATH = os.path.join(SCRIPT_DIR, "mirror_settings.json")
MIRROR_KEYS = "1234567890 Z F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12"  # copied unless changed in MIRROREDIT
MIRROR_LOOK_SECONDS = 0.005  # how often the keys are looked at
MIRROR_RESS_GAP_SECONDS = 8  # the healer's cast: no next resurrection before this long
MODIFIER_KEYS = (0x10, 0x11, 0x12, 0x5B, 0x5C)  # Shift, Ctrl, Alt, the Windows keys

# MULTIBAR overlay button: opens a sidebar at the right edge of the screen
# with a live preview of every game window; click one to switch to it.
GAME_PROCESS_NAMES = ("l2.bin", "l2.exe")  # the game's program file, lower case
INSTANCE_PREVIEW_WIDTH = 260  # px; smaller when many games don't fit the screen
# The previews are labelled with each game's character name ("112 GayPing"),
# read from its status window (above the CP/HP/MP/VP bars, wherever it has
# been moved) whenever that game is in front.
CHARACTER_NAME_INTERVAL_SECONDS = 3.0

# 2 SPOTS overlay button (called AUTOWALK in the code and the log): walks
# holding these keys in turn - W until you get
# a target, a pause, then S until the next target, a pause, then W again...
AUTOWALK_KEYS = "ws"
AUTOWALK_TARGET_PAUSE = 5.0  # seconds to wait once you have a target
AUTOWALK_KEY = "w"  # the forward key (AUTO-ROAM walks with it)

# A. RESS / A. PARTY overlay buttons: while on, watch for the "... is
# attempting to do a resurrection that restores ... XP. Accept?" / "Do you
# accept party invitation?" dialog and click its green OK.
RESS_REGION = (560, 330, 800, 420)  # x, y, w, h: middle of the screen
RESS_ANCHOR = ("middle", "middle")
PARTY_REGION = (330, 860, 440, 220)  # x, y, w, h: bottom left, over the chat
PARTY_ANCHOR = ("start", "end")
RESS_OCR_SCALE = 2
RESS_CHECK_SECONDS = 1.0
RESS_AFTER_CLICK_SECONDS = 1.0  # wait after clicking OK before looking again
RESS_AUTO_HUNT_SECONDS = 2.0  # A. RESS: after OK on a resurrection, Z (Auto Hunt) this much later
RESS_BACKGROUND_RETRY_SECONDS = 5.0  # OK in a background game didn't work: next try this much later

# RETALIATE overlay button: while on, watches for the pink "you're being
# attacked" icon; when it appears: click it a few times, hold left Ctrl and
# turn SPAM on. When the icon has been gone a while: let go of Ctrl, SPAM off.
RETALIATE_CLICKS = 3
RETALIATE_CLICK_GAP = 0.15  # seconds between those clicks
RETALIATE_ICON_GONE_SECONDS = 3.0  # icon gone this long = attack over
RETALIATE_CHECK_SECONDS = 0.3  # how often to look for the icon
# Where to look for it: the whole game window except the top 90 px (status
# and buff icons) and the bottom 40 px (EXP bar).
RETALIATE_MARGINS = (90, 40)
RETALIATE_MATCH = 40  # max average colour difference from the saved icon
# The icon's picture: 9x9 points 4 px apart around its centre (RGB hex).
RETALIATE_ICON_TEMPLATE = (
    "79062e2a071c200516b7418a711e49732552ed7de12305120d0004c842821c0414030101"
    "f879dfef86e1fadfd5f5dcd2060000350d1f040000be4e553b110dffc0fdce3a95f4c8c7"
    "f4c8c78d38721f040d9e3b22030001be4e552d080f180916fde8e383514b873e5f310718"
    "71281ff9a126fad13ba2360cfce3dae1b8b69c6661cd9699c8b0ad210a18fcf055f6e2ca"
    "f2cdb89c735bfffaf9cc9f94fff9fabd88852b091ebb721f7e463fad7862f6e2ca782136"
    "cc9f94dcb7b5b89897bc6d20d15e23e29124aa5e66c2938b721a424d0f25ecd7d3978685"
    "92362ca33e281404091e09171f16286f163b490c205a26348d7a7e")

# AUTO-ROAM overlay button: wander inside a circle around the spot where it
# was started. Each step turns the camera (right-button drag) and walks
# forward for a moment; position is tracked by adding up turns and walking
# time, measured in seconds of walking (no minimap needed).
SHOW_AUTO_ROAM = False  # True puts the AUTO-ROAM button back on the overlay
SHOW_TWO_SPOTS = False  # True puts the 2 SPOTS (autowalk) button back on the overlay
SHOW_START = False  # True puts the clicker's Start/Pause button back on the overlay
ROAM_RADIUS_SECONDS = 5.0  # circle radius: seconds of walking from the start
ROAM_STEP_SECONDS = (1.0, 2.0)  # each walk lasts a random time in this range
ROAM_DEG_PER_PIXEL = 0.228  # camera turn per pixel of right-drag (measured)
ROAM_TURN_POINT = (960, 600)  # where the mouse sits while turning the camera
# Every few steps it walks back to the middle and checks it's really there by
# comparing the view (camera turned back to the starting direction) with the
# screenshot taken at the start; if it's off, it tries short steps in a few
# directions and keeps whichever brings the view closest to the start.
ROAM_CHECK_EVERY = 6  # roaming steps between returns to the middle
ROAM_VIEW_MATCH = 3.0  # view difference at or below this = back in the middle
ROAM_PROBE_SECONDS = 0.4  # length of each short search step near the middle
ROAM_PROBE_ROUNDS = 6  # search rounds before taking a fresh start screenshot
ROAM_START_SCREENSHOT = os.path.join(CAPTURE_DIR, "roam_start.png")

# SCAN SHOPS overlay button: opens every Sell private store on screen, hovers
# each item and reads its tooltip. It only reports - it never buys.
SHOW_SCAN_SHOPS = False  # True puts the SCAN SHOPS button back on the overlay
SCAN_SLOT_PITCH = 36.3  # pixels between item slots in a store window
SCAN_SLOT_COLS, SCAN_SLOT_ROWS = 6, 7
SCAN_TOOLTIP_SCALE = 3  # tooltips are read enlarged, like the target window
SCAN_NAME_MATCH = 0.8  # how close (0-1) an OCR'd name must be to the search
SCAN_RESULTS_PATH = os.path.join(SCRIPT_DIR, "market_scan.csv")

MINIMIZE_CONSOLE = True  # minimize the cmd window when the script starts

# Everything the script prints also goes to this file (the console window of
# an administrator run can't be read by other programs).
LOG_PATH = os.path.join(SCRIPT_DIR, "random_clicker.log")

INPUT_MOUSE = 0
INPUT_KEYBOARD = 1
KEYEVENTF_KEYUP = 0x0002
KEYEVENTF_UNICODE = 0x0004
KEYEVENTF_SCANCODE = 0x0008
MAPVK_VK_TO_VSC = 0
VK_RETURN = 0x0D
MOUSEEVENTF_MOVE = 0x0001
MOUSEEVENTF_LEFTDOWN = 0x0002
MOUSEEVENTF_LEFTUP = 0x0004
MOUSEEVENTF_RIGHTDOWN = 0x0008
MOUSEEVENTF_RIGHTUP = 0x0010
MOUSEEVENTF_VIRTUALDESK = 0x4000
MOUSEEVENTF_ABSOLUTE = 0x8000
MOUSEEVENTF_WHEEL = 0x0800
SM_XVIRTUALSCREEN, SM_YVIRTUALSCREEN = 76, 77
SM_CXVIRTUALSCREEN, SM_CYVIRTUALSCREEN = 78, 79
VK_SHIFT, VK_CONTROL, VK_MENU = 0x10, 0x11, 0x12

user32 = ctypes.windll.user32
user32.SetProcessDPIAware()  # use real pixel coordinates on scaled displays
user32.VkKeyScanW.restype = ctypes.c_short
user32.GetDC.restype = wt.HDC
user32.GetDC.argtypes = [wt.HWND]
user32.ReleaseDC.argtypes = [wt.HWND, wt.HDC]

gdi32 = ctypes.windll.gdi32
gdi32.CreateCompatibleDC.restype = wt.HDC
gdi32.CreateCompatibleDC.argtypes = [wt.HDC]
gdi32.CreateCompatibleBitmap.restype = wt.HBITMAP
gdi32.CreateCompatibleBitmap.argtypes = [wt.HDC, ctypes.c_int, ctypes.c_int]
gdi32.SelectObject.restype = wt.HGDIOBJ
gdi32.SelectObject.argtypes = [wt.HDC, wt.HGDIOBJ]
gdi32.BitBlt.argtypes = [wt.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                         wt.HDC, ctypes.c_int, ctypes.c_int, wt.DWORD]
gdi32.GetDIBits.argtypes = [wt.HDC, wt.HBITMAP, wt.UINT, wt.UINT, ctypes.c_void_p,
                            ctypes.c_void_p, wt.UINT]
gdi32.DeleteObject.argtypes = [wt.HGDIOBJ]
gdi32.DeleteDC.argtypes = [wt.HDC]
gdi32.SetStretchBltMode.argtypes = [wt.HDC, ctypes.c_int]
gdi32.StretchBlt.argtypes = [wt.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                             wt.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                             wt.DWORD]


class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]


class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [
        ("biSize", wt.DWORD),
        ("biWidth", wt.LONG),
        ("biHeight", wt.LONG),
        ("biPlanes", wt.WORD),
        ("biBitCount", wt.WORD),
        ("biCompression", wt.DWORD),
        ("biSizeImage", wt.DWORD),
        ("biXPelsPerMeter", wt.LONG),
        ("biYPelsPerMeter", wt.LONG),
        ("biClrUsed", wt.DWORD),
        ("biClrImportant", wt.DWORD),
    ]


class MOUSEINPUT(ctypes.Structure):
    _fields_ = [
        ("dx", ctypes.c_long),
        ("dy", ctypes.c_long),
        ("mouseData", ctypes.c_ulong),
        ("dwFlags", ctypes.c_ulong),
        ("time", ctypes.c_ulong),
        ("dwExtraInfo", ctypes.c_size_t),
    ]


class KEYBDINPUT(ctypes.Structure):
    _fields_ = [
        ("wVk", ctypes.c_ushort),
        ("wScan", ctypes.c_ushort),
        ("dwFlags", ctypes.c_ulong),
        ("time", ctypes.c_ulong),
        ("dwExtraInfo", ctypes.c_size_t),
    ]


class HARDWAREINPUT(ctypes.Structure):
    _fields_ = [
        ("uMsg", ctypes.c_ulong),
        ("wParamL", ctypes.c_ushort),
        ("wParamH", ctypes.c_ushort),
    ]


class _INPUTUNION(ctypes.Union):
    _fields_ = [("mi", MOUSEINPUT), ("ki", KEYBDINPUT), ("hi", HARDWAREINPUT)]


class INPUT(ctypes.Structure):
    _fields_ = [("type", ctypes.c_ulong), ("u", _INPUTUNION)]


def screen_size():
    return user32.GetSystemMetrics(0), user32.GetSystemMetrics(1)


def cursor_pos():
    pt = POINT()
    user32.GetCursorPos(ctypes.byref(pt))
    return pt.x, pt.y


def in_corner(x, y, width, height):
    near_x = x <= CORNER_MARGIN or x >= width - 1 - CORNER_MARGIN
    near_y = y <= CORNER_MARGIN or y >= height - 1 - CORNER_MARGIN
    return near_x and near_y


def mouse_input(flags, dx=0, dy=0):
    inp = INPUT(type=INPUT_MOUSE)
    inp.u.mi = MOUSEINPUT(dx, dy, 0, flags, 0, 0)
    return inp


def game_client_rect(hwnd=None):
    """(x, y, width, height) on screen of the game's picture (its window
    without the title bar and borders). hwnd defaults to the game in use;
    the whole screen if it isn't a game window."""
    hwnd = hwnd or game_hwnd()
    if hwnd and _u32.IsWindow(hwnd) and hwnd in game_windows():
        width, height = client_size(hwnd)
        if width > 0 and height > 0:
            origin = POINT(0, 0)
            _u32.ClientToScreen(hwnd, ctypes.byref(origin))
            return origin.x, origin.y, width, height
    return (0, 0, *screen_size())


def game_region(region, anchor, hwnd=None):
    """A region measured on a REFERENCE_SIZE game, moved to the same place on
    the real game window: pinned to its left/top edge, middle, or right/
    bottom edge as `anchor` says (see REFERENCE_SIZE). Screen coordinates."""
    gx, gy, gw, gh = game_client_rect(hwnd)
    x, y, w, h = region
    w, h = min(w, gw), min(h, gh)

    def place(v, size, ref, real, pin):
        if pin == "middle":
            v = v + (real - ref) / 2
        elif pin == "end":
            v = v + real - ref
        return max(0, min(round(v), real - size))

    return (gx + place(x, w, REFERENCE_SIZE[0], gw, anchor[0]),
            gy + place(y, h, REFERENCE_SIZE[1], gh, anchor[1]), w, h)


def in_excluded_region(x, y):
    regions = list(CLICK_EXCLUDED_REGIONS)
    m = OVERLAY_CLICK_MARGIN
    for ox, oy, ow, oh in overlay_rects.get() or []:
        regions.append((ox - m, oy - m, ow + 2 * m, oh + 2 * m))
    return any(rx <= x < rx + rw and ry <= y < ry + rh for rx, ry, rw, rh in regions)


def random_game_point(width, height, tries=1000):
    """A random point in the game world: not on an interface panel and away
    from the screen edges (so it never lands in a pause corner).
    Returns None if no such point is found."""
    for _ in range(tries):
        x = random.randint(CORNER_MARGIN + 1, width - 2 - CORNER_MARGIN)
        y = random.randint(CORNER_MARGIN + 1, height - 2 - CORNER_MARGIN)
        if not in_excluded_region(x, y):
            return x, y
    return None


def click(x, y, right=False):
    """Inject a click the way Chrome Remote Desktop does
    (remoting/host/input_injector_win.cc): absolute coordinates normalized
    to 0..65535 across the virtual desktop, with the move, button-down and
    button-up events sent together in a single SendInput call.
    right=True: a right click."""
    vx = user32.GetSystemMetrics(SM_XVIRTUALSCREEN)
    vy = user32.GetSystemMetrics(SM_YVIRTUALSCREEN)
    vw = user32.GetSystemMetrics(SM_CXVIRTUALSCREEN)
    vh = user32.GetSystemMetrics(SM_CYVIRTUALSCREEN)
    if vw <= 1 or vh <= 1:
        return
    rx = min(max(x - vx, 0), vw)
    ry = min(max(y - vy, 0), vh)
    nx = (rx * 65535) // (vw - 1)
    ny = (ry * 65535) // (vh - 1)
    inputs = (INPUT * 3)(
        mouse_input(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE | MOUSEEVENTF_VIRTUALDESK, nx, ny),
        mouse_input(MOUSEEVENTF_RIGHTDOWN if right else MOUSEEVENTF_LEFTDOWN),
        mouse_input(MOUSEEVENTF_RIGHTUP if right else MOUSEEVENTF_LEFTUP),
    )
    if user32.SendInput(3, inputs, ctypes.sizeof(INPUT)) != 3:
        print(f"SendInput failed (error {ctypes.GetLastError()})")


def is_admin():
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except OSError:
        return False


def key_combo_for(char):
    """Return (virtual key, required modifier keys) that type `char`
    on the current keyboard layout, e.g. Shift+[ on a US layout."""
    result = user32.VkKeyScanW(ord(char))
    if result == -1:
        raise SystemExit(f"The key {char!r} is not on the current keyboard layout.")
    vk = result & 0xFF
    flags = (result >> 8) & 0xFF
    modifiers = []
    if flags & 1:
        modifiers.append(VK_SHIFT)
    if flags & 2:
        modifiers.append(VK_CONTROL)
    if flags & 4:
        modifiers.append(VK_MENU)
    return vk, modifiers


def is_down(vk):
    return bool(user32.GetAsyncKeyState(vk) & 0x8000)


class LatestValue:
    """A value one thread writes and others read."""

    def __init__(self):
        self._lock = threading.Lock()
        self._value = None

    def get(self):
        with self._lock:
            return self._value

    def set(self, value):
        with self._lock:
            self._value = value


class ClickerState:
    """Clicker on/off state and click count, shared by the clicker thread
    and the overlay."""

    def __init__(self):
        self._lock = threading.Lock()
        self._active = False
        self._clicks = 0

    def toggle(self):
        with self._lock:
            self._active = not self._active

    def pause(self):
        with self._lock:
            self._active = False

    def add_click(self):
        with self._lock:
            self._clicks += 1
            return self._clicks

    def snapshot(self):
        """Returns (active, clicks)."""
        with self._lock:
            return self._active, self._clicks


clicker_state = ClickerState()
current_target = LatestValue()  # latest target name (OCR), or None if no target
# The current target read straight from memory (no OCR): None = memory isn't
# driving the display (fall back to OCR), {"id": None} = memory on, no target,
# {"id": <template id>} = a target. Just the template id - monster names come
# from a template-id list the user supplies later.
target_mem = LatestValue()
TARGET_MEM_INTERVAL = 0.4
# Watchlist of players to warn about, by object id (cid, read from memory) ->
# name (typed by the user while targeting them). Memory has no readable player
# name, but the cid is reliable, so the user names each cid once.
watched_players = {}            # {cid(str): name}
nearby_watched = LatestValue()  # [(name, dist)] of watched players currently in range, or None
watch_warn_dist = LatestValue()  # world units: warn when a watched player is this close
WATCH_WARN_DEFAULT = 1500.0
PLAYER_WATCH_INTERVAL = 2.0     # seconds between scans for watched players
WATCH_PLAYERS_PATH = os.path.join(SCRIPT_DIR, "watch_players.json")
NAME_MEMORY_INTERVAL = 3.0      # seconds between reading each game's own name from memory
# Character cid (the server object id, the same in every client) -> name, learned
# from each running client's own name in memory. Lets Watch name the user's own
# characters without typing, and names any of them that come near.
known_character_cids = {}

# Named radar: a cid->name map of every object the client knows (players and
# NPCs), rebuilt by a periodic read-only memory scan while the Radar is open,
# and the nearby named list derived from it each tick.
NAME_MAP_INTERVAL = 20.0        # seconds between full object-name scans (heavy ~5s)
RADAR_LIST_RADIUS = 3000.0      # how far to list named objects in the Radar
object_names = {}               # cid(int) -> name, from the memory scan
_object_names_lock = threading.Lock()
nearby_named_list = LatestValue()  # [(dist, name, is_player)] for the Radar, or None
radar_open = LatestValue()      # True while a Radar window is open (gates the scan)


def _load_watched():
    try:
        with open(WATCH_PLAYERS_PATH, encoding="utf-8") as f:
            d = json.load(f)
        watched_players.clear()
        watched_players.update({str(k): str(v) for k, v in d.get("players", {}).items()})
        watch_warn_dist.set(float(d.get("warn_dist", WATCH_WARN_DEFAULT)))
    except Exception:
        watch_warn_dist.set(WATCH_WARN_DEFAULT)


def _save_watched():
    try:
        with open(WATCH_PLAYERS_PATH, "w", encoding="utf-8") as f:
            json.dump({"players": watched_players,
                       "warn_dist": watch_warn_dist.get() or WATCH_WARN_DEFAULT}, f, indent=1)
    except Exception as e:
        print(f"WATCH: couldn't save the watchlist: {e}")


_load_watched()
ocr_status = LatestValue()  # None while starting, "on", or why OCR is off
last_screenshot_time = LatestValue()  # time.monotonic() of the last saved screenshot
overlay_rects = LatestValue()  # [(x, y, width, height)] of the overlay windows on screen
game_window = LatestValue()  # the last window in front that isn't one of ours (the game)
multibar_tiles = LatestValue()  # [(game window, x, y, w, h)] of MULTIBAR's live previews on screen
ui_requests = []  # things other threads (the phone) ask the overlay to do, e.g. "open multibar"


def game_hwnd():
    """The game's window: the last foreign window that was in front. Overlay
    buttons use it instead of 'the window in front', since hovering over the
    overlay makes the overlay the window in front."""
    return game_window.get() or user32.GetForegroundWindow()


names_editor_open = threading.Event()  # set while the EDIT CP window is open
scan_window_open = threading.Event()  # set while the SCAN SHOPS window is open


def overlay_input_open():
    """True while an overlay window you can type into is open, so hotkeys
    and key spam must not fire."""
    return (names_editor_open.is_set() or scan_window_open.is_set() or spam_editor_open.is_set()
            or mirror_editor_open.is_set() or wtp_window_open.is_set())


def load_names(path, slots):
    """Read one name per line; always returns `slots` entries ("" = empty)."""
    try:
        with open(path, encoding="utf-8") as f:
            names = [line.strip() for line in f.read().splitlines()]
    except FileNotFoundError:
        names = []
    return (names + [""] * slots)[:slots]


def save_names(path, names):
    temp_path = path + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        f.write("\n".join(names) + "\n")
    os.replace(temp_path, path)


cp_names = LatestValue()  # list of CP_NAME_SLOTS names, "" for an empty position
cp_names.set(load_names(CP_NAMES_PATH, CP_NAME_SLOTS))


def clicker_loop(stop_event):
    """Click while the clicker is on (only its overlay button turns it on or
    off - there are no hotkeys), until stop_event is set."""
    width, height = screen_size()
    print(f"Screen: {width}x{height}.")
    if is_admin():
        print("Running as administrator: clicks can reach admin windows too.")
    else:
        print("NOT running as administrator: Windows will silently drop clicks "
              "on apps that run as administrator.")
    print("Use the overlay buttons; moving the mouse into a screen corner pauses "
          "clicking. Ctrl+C here quits.")

    was_active = False
    next_click = 0.0
    while not stop_event.is_set():
        active, _ = clicker_state.snapshot()
        if active and in_corner(*cursor_pos(), width, height):
            clicker_state.pause()
            active = False
            print("Mouse in a corner - pausing.")

        # Started or paused here, by the key, or by the overlay button.
        if active != was_active:
            print("Clicking STARTED." if active else "Clicking PAUSED.")
            next_click = time.monotonic()
            was_active = active

        if active and time.monotonic() >= next_click:
            point = random_game_point(width, height)
            if point is None:
                print("No clickable game-world area left - check CLICK_EXCLUDED_REGIONS.")
                clicker_state.pause()
                continue
            x, y = point
            click(x, y)
            print(f"Click {clicker_state.add_click()} at ({x}, {y})")
            next_click += INTERVAL_SECONDS

        stop_event.wait(POLL_SECONDS)
    print(f"Clicker stopped. Total clicks: {clicker_state.snapshot()[1]}")


def capture_screen():
    """Grab the primary screen. Returns (width, height, BGRA pixel bytes),
    top row first."""
    width, height = screen_size()
    return capture_region(0, 0, width, height)


def capture_region(x, y, w, h, scale=1):
    """Grab a w x h rectangle of the screen at (x, y), enlarged `scale` times.
    Returns (width, height, BGRA pixel bytes), top row first."""
    width, height = w * scale, h * scale
    screen_dc = user32.GetDC(None)
    mem_dc = gdi32.CreateCompatibleDC(screen_dc)
    bitmap = gdi32.CreateCompatibleBitmap(screen_dc, width, height)
    old = gdi32.SelectObject(mem_dc, bitmap)
    try:
        if scale == 1:
            gdi32.BitBlt(mem_dc, 0, 0, w, h, screen_dc, x, y, SRCCOPY | CAPTUREBLT)
        else:
            # Blocky enlarging: in testing, smooth (HALFTONE) enlarging made
            # OCR split "JUMP" into "JU M p".
            gdi32.SetStretchBltMode(mem_dc, COLORONCOLOR)
            gdi32.StretchBlt(mem_dc, 0, 0, width, height, screen_dc, x, y, w, h,
                             SRCCOPY | CAPTUREBLT)
        header = BITMAPINFOHEADER()
        header.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        header.biWidth = width
        header.biHeight = -height  # negative = top-down rows
        header.biPlanes = 1
        header.biBitCount = 32
        header.biCompression = BI_RGB
        pixels = ctypes.create_string_buffer(width * height * 4)
        if not gdi32.GetDIBits(mem_dc, bitmap, 0, height, pixels,
                               ctypes.byref(header), DIB_RGB_COLORS):
            raise OSError("GetDIBits failed")
        return width, height, pixels.raw
    finally:
        gdi32.SelectObject(mem_dc, old)
        gdi32.DeleteObject(bitmap)
        gdi32.DeleteDC(mem_dc)
        user32.ReleaseDC(None, screen_dc)


def encode_png(width, height, bgra):
    """Encode BGRA pixels as an RGB PNG file (bytes)."""
    rgb = bytearray(width * height * 3)
    rgb[0::3] = bgra[2::4]
    rgb[1::3] = bgra[1::4]
    rgb[2::3] = bgra[0::4]
    stride = width * 3
    # Each row starts with filter type 0 (none).
    raw = b"".join(b"\x00" + rgb[i:i + stride] for i in range(0, len(rgb), stride))

    def chunk(kind, data):
        return (struct.pack(">I", len(data)) + kind + data
                + struct.pack(">I", zlib.crc32(kind + data)))

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))


def screenshot_loop(stop_event):
    """Save a screenshot to SCREENSHOT_PATH every SCREENSHOT_INTERVAL_SECONDS,
    replacing the previous one, until stop_event is set."""
    print(f"Saving a screenshot every {SCREENSHOT_INTERVAL_SECONDS:g}s to {SCREENSHOT_PATH}")
    temp_path = SCREENSHOT_PATH + ".tmp"
    saved = 0
    next_shot = time.monotonic()
    while not stop_event.is_set():
        try:
            png = encode_png(*capture_screen())
            with open(temp_path, "wb") as f:
                f.write(png)
            # Swap in the new file in one step, so readers never see half a picture.
            os.replace(temp_path, SCREENSHOT_PATH)
            saved += 1
            last_screenshot_time.set(time.monotonic())
        except OSError as e:
            print(f"Screenshot failed: {e}")
        next_shot += SCREENSHOT_INTERVAL_SECONDS
        # If a capture ran long, skip missed slots instead of bursting.
        next_shot = max(next_shot, time.monotonic())
        stop_event.wait(next_shot - time.monotonic())
    print(f"Screenshots stopped. Total saved: {saved}")


def create_ocr_engine():
    from winrt.windows.globalization import Language
    from winrt.windows.media.ocr import OcrEngine

    language = Language(TARGET_OCR_LANGUAGE)
    if OcrEngine.is_language_supported(language):
        return OcrEngine.try_create_from_language(language)
    return OcrEngine.try_create_from_user_profile_languages()


async def ocr_boxes(engine, width, height, bgra):
    """Run Windows OCR on BGRA pixels. Returns one (text, x0, y0, x1, y1)
    per recognized line, with the line's box in image pixels."""
    from winrt.windows.graphics.imaging import BitmapPixelFormat, SoftwareBitmap
    from winrt.windows.storage.streams import DataWriter

    # Screen captures can have alpha 0; make every pixel opaque so the OCR
    # engine doesn't treat the image as transparent.
    pixels = bytearray(bgra)
    pixels[3::4] = b"\xff" * (len(pixels) // 4)
    writer = DataWriter()
    writer.write_bytes(pixels)
    bitmap = SoftwareBitmap.create_copy_from_buffer(
        writer.detach_buffer(), BitmapPixelFormat.BGRA8, width, height)
    result = await engine.recognize_async(bitmap)
    boxes = []
    for line in result.lines:
        # OCR sometimes joins unrelated text on the same row (a player's name
        # next to a window title), so split a line wherever there's a wide gap.
        segments = [[]]
        for word in line.words:
            rect = word.bounding_rect
            if segments[-1]:
                prev = segments[-1][-1].bounding_rect
                if rect.x - (prev.x + prev.width) > 2.5 * max(rect.height, prev.height):
                    segments.append([])
            segments[-1].append(word)
        for words in segments:
            text = " ".join(word.text for word in words).strip()
            rects = [word.bounding_rect for word in words]
            if not text:
                continue
            boxes.append((text, int(min(r.x for r in rects)), int(min(r.y for r in rects)),
                          int(max(r.x + r.width for r in rects)),
                          int(max(r.y + r.height for r in rects))))
    return boxes


async def ocr_lines(engine, width, height, bgra):
    """Run Windows OCR on BGRA pixels. Returns the recognized lines of text."""
    return [text for text, *_ in await ocr_boxes(engine, width, height, bgra)]


def whiten(bgra):
    """Make coloured text (e.g. green and red prices) as readable as white
    text: every pixel becomes grey at the level of its brightest channel."""
    level = bytes(map(max, bgra[0::4], bgra[1::4], bgra[2::4]))
    out = bytearray(len(bgra))
    out[0::4] = out[1::4] = out[2::4] = level
    return bytes(out)


async def ocr_region(engine, x, y, w, h, scale=1, whiten_text=False):
    """OCR a screen rectangle (enlarged `scale` times, optionally whitened).
    Returns lines as (text, x0, y0, x1, y1) in screen coordinates."""
    width, height, bgra = capture_region(x, y, w, h, scale)
    if whiten_text:
        bgra = whiten(bgra)
    return [(text, x + x0 // scale, y + y0 // scale, x + x1 // scale, y + y1 // scale)
            for text, x0, y0, x1, y1 in await ocr_boxes(engine, width, height, bgra)]


_AMOUNT_WORDS = {"billion": 10 ** 9, "million": 10 ** 6, "thousand": 10 ** 3}


def amount_from_words(text):
    """'(29 Billion 366 Million 100 Thousand Adena)' -> 29366100000."""
    parts = re.findall(r"(\d+)\s*(billion|million|thousand)?", text.lower())
    return sum(int(n) * _AMOUNT_WORDS.get(unit, 1) for n, unit in parts) if parts else None


def amount_from_digits(text):
    """'Unit Price : 48,700,000 Adena' -> 48700000 (digits after the colon)."""
    digits = re.sub(r"\D", "", text.split(":", 1)[-1])
    return int(digits) if digits else None


def compact(text):
    return re.sub(r"[^a-z0-9]", "", text.lower())


def parse_item_tooltip(lines):
    """Read a store item's tooltip lines (text, x0, y0, x1, y1).
    Sell stores show 'Name (qty)', 'Unit Price : N Adena' (or just
    'Price : N Adena' for a single item), 'Total Price : N Adena' and the
    total in words. Buy stores show 'Price : For Each N Adena', the unit
    price in words and 'Quantity : N'.
    Windows OCR usually can't read the game's coloured price digits, but
    reads the price in words reliably, so the words are the main source:
    the total (sell) or unit price (buy), with unit = total / quantity,
    which must divide exactly. 'verified' is True only when readable digits
    agree with the words. Returns a dict, or None if there's no price."""
    lines = sorted(lines, key=lambda ln: (ln[2], ln[1]))
    price_i = next((i for i, ln in enumerate(lines) if "price" in compact(ln[0])), None)
    if price_i is None:
        return None
    px = lines[price_i][1]
    # The name is the closest real line above the price inside the tooltip:
    # tooltip lines never start left of the price line, and stray bits of
    # game text behind the tooltip's edge are short.
    above = [ln for ln in lines[:price_i] if px - 10 <= ln[1] <= px + 80
             and len(re.findall(r"[A-Za-z]", ln[0])) >= 3]
    raw_name = above[-1][0] if above else ""
    m = re.search(r"\((\d[\d,]*)\)?\s*$", raw_name)
    qty = int(m.group(1).replace(",", "")) if m else None
    name = re.sub(r"\s*\(\d[\d,]*\)?\s*$", "", raw_name).strip()

    unit = total = words = None
    words_is_unit = False
    for text, *_ in lines[price_i:price_i + 6]:
        key = compact(text)
        if key.startswith("totalprice"):
            total = amount_from_digits(text)
        elif key.startswith(("unitprice", "price")):
            unit = amount_from_digits(text)
        elif key.startswith("quantity"):
            qty = amount_from_digits(text)
        elif text.lstrip().startswith("(") and "adena" in key:
            words = amount_from_words(text)
            words_is_unit = "foreach" in key
    qty = qty or 1
    digit_unit, digit_total = unit, total
    if words is None:
        return None
    if words_is_unit:
        unit, total = words, words * qty
        verified = digit_unit == words
    else:
        if words % qty:
            return None  # the words can't be right if they don't divide by the quantity
        total, unit = words, words // qty
        verified = digit_total == words or (digit_unit is not None and digit_unit * qty == words)
    return {"name": name, "qty": qty, "unit": unit, "total": total, "verified": verified}


SHOP_SIGN_WORDS = ("privatestore", "storebuy", "storesell", "workshop", "packagesale")


def parse_target_name(lines):
    """Pick the target name out of the target window's lines of text.
    The window shows the name, then "Clan ..." and "Alliance ..." lines.
    In town a player shop's floating sign ("<Private Store - Buy>" and what
    it sells) can sit where the target window goes: that's no target."""
    if any(line.lstrip().startswith("<") or any(w in compact(line) for w in SHOP_SIGN_WORDS)
           for line in lines):
        return None
    for line in lines:
        if not line.lower().startswith(("clan", "alliance")):
            return line
    return None


character_names = {}  # game window -> character name read from its status window
# The names are kept in this file too, so a restart of the helper still knows
# which open game window is which character (a window is only matched again
# while it's the same game program that was running when its name was read).
CHARACTER_NAMES_PATH = os.path.join(SCRIPT_DIR, "character_names.json")
_name_candidates = {}  # game window -> a new name read once (needs a second read)


def _window_pid(hwnd):
    pid = wt.DWORD()
    user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
    return pid.value


def save_character_names():
    data = {str(int(h)): {"name": n, "pid": _window_pid(h)} for h, n in character_names.items()}
    try:
        temp_path = CHARACTER_NAMES_PATH + ".tmp"
        with open(temp_path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=1)
        os.replace(temp_path, CHARACTER_NAMES_PATH)
    except OSError as e:
        print(f"MULTIBAR: could not save the character names: {e}")


def load_character_names():
    """Names of the game windows that are still open (same window, same game)."""
    try:
        with open(CHARACTER_NAMES_PATH, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError):
        return
    for hwnd_text, entry in data.items() if isinstance(data, dict) else ():
        try:
            hwnd = int(hwnd_text)
        except ValueError:
            continue
        if (isinstance(entry, dict) and user32.IsWindow(hwnd)
                and _window_pid(hwnd) == entry.get("pid") and entry.get("name")):
            character_names[hwnd] = re.sub(r"^\W+|\W+$", "", str(entry["name"])) or str(entry["name"])
    if character_names:
        print(f"MULTIBAR: remembered {', '.join(character_names.values())}.")
# Set while MULTIBAR brings each unnamed game to the front to read its name.
name_discovery = threading.Event()
_front_since = [None, 0.0]  # [game window in front, time.monotonic() it came to the front]
# The CP / HP / MP / VP labels at the left of the status window's bars, as
# the game draws them (# = light text pixel), 13 px apart.
STATUS_LABELS = {
    "CP": ("...###...#####..",
           "..#...#...#...#.",
           ".#........#...#.",
           ".#........#...#.",
           ".#........####..",
           ".#........#.....",
           "..#...#...#.....",
           "...###...###...."),
    "HP": (".##..###.#####..",
           ".#....#...#...#.",
           ".#....#...#...#.",
           ".######...#...#.",
           ".#....#...####..",
           ".#....#...#.....",
           ".#....#...#.....",
           ".##...##.###...."),
    "MP": (".#....#..#####..",
           ".##...#...#...#.",
           ".##..##...#...#.",
           ".#...##...#...#.",
           ".#.##.#...####..",
           ".#.##.#...#.....",
           ".#....#...#.....",
           "##....#..###...."),
    "VP": ("###..###.#####..",
           ".#....#...#...#.",
           ".#........#...#.",
           "..#..#....#...#.",
           "..#..#....####..",
           "...##.....#.....",
           "...##.....#.....",
           ".........###...."),
}
STATUS_LABEL_PITCH = 13  # px from one label to the next
STATUS_TEXT_LEVEL = 140  # a pixel is label text when R, G and B are all at least this
_LABEL_ROWS = {name: [bytes(c == "#" for c in row) for row in rows]
               for name, rows in STATUS_LABELS.items()}
_P_TOP = b"\x00\x01\x01\x01\x01\x01\x00"  # top of the P every label ends with
_P_COLUMN = 8  # where _P_TOP (with its blank pixel before) starts inside a label


def light_text_mask(bgra):
    """One byte per pixel: 1 where R, G and B are all >= STATUS_TEXT_LEVEL."""
    table = bytes(int(v >= STATUS_TEXT_LEVEL) for v in range(256))
    n = len(bgra) // 4
    mask = (int.from_bytes(bgra[0::4].translate(table), "big")
            & int.from_bytes(bgra[1::4].translate(table), "big")
            & int.from_bytes(bgra[2::4].translate(table), "big"))
    return mask.to_bytes(n, "big")


def find_status_labels(width, height, bgra):
    """Find the status window by its CP, HP, MP and VP labels stacked 13 px
    apart (at least 3 of the 4 must match). Returns [(x, y)] of the top left
    of the CP label."""
    mask = light_text_mask(bgra)
    names = list(STATUS_LABELS)

    def mismatches(name, x, y):
        if x < 0 or y < 0 or x + 16 > width or y + 8 > height:
            return 99
        return sum((int.from_bytes(mask[(y + r) * width + x:(y + r) * width + x + 16], "big")
                    ^ int.from_bytes(row, "big")).bit_count()
                   for r, row in enumerate(_LABEL_ROWS[name]))

    found = []
    for y in range(height):
        row = mask[y * width:(y + 1) * width]
        x = row.find(_P_TOP)
        while x >= 0:
            # This P could belong to any of the four labels.
            for k in range(4):
                lx, ly = x - _P_COLUMN, y - k * STATUS_LABEL_PITCH
                if (lx, ly) in found:
                    continue
                good = sum(mismatches(name, lx, ly + i * STATUS_LABEL_PITCH) <= 6
                           for i, name in enumerate(names))
                if good >= 3:
                    found.append((lx, ly))
            x = row.find(_P_TOP, x + 1)
    return found

async def read_character_name(engine):
    """If a game window is in front, find its status window (wherever it
    has been moved) by the CP / HP / MP / VP labels, and save the character
    name above them (after the level number) in character_names."""
    hwnd = user32.GetForegroundWindow()
    if hwnd not in game_windows():
        return
    # Right after a switch the screen can still show the previous game, so
    # only read once this game has been in front for a moment.
    if _front_since[0] != hwnd:
        _front_since[:] = [hwnd, time.monotonic()]
    if time.monotonic() - _front_since[1] < 0.5:
        return
    origin = POINT(0, 0)
    _u32.ClientToScreen(hwnd, ctypes.byref(origin))
    cw, ch = client_size(hwnd)
    if cw <= 0 or ch <= 0:
        return

    width, height, bgra = capture_region(origin.x, origin.y, cw, ch)
    spots = find_status_labels(width, height, bgra)
    if not spots:
        return
    # The name line ("112 GayPing") sits just above the CP label.
    x, y = spots[0]
    lines = await ocr_region(engine, origin.x + max(0, x - 9),
                             origin.y + max(0, y - 27), 220, 26, scale=2)
    # Drop the level and any bit of the level box's frame read as , or |
    name = re.sub(r"^\W*\d+\W*", "", lines[-1][0]).strip() if lines else ""
    name = re.sub(r"^\W+|\W+$", "", name)  # stray marks at either end
    if len(re.findall(r"\w", name)) < 2 or " " in name:  # character names have no spaces
        return
    # Spam settings are kept per name, so a misread ("SushiSlaye") must not
    # replace a good name: a new name only counts once it's read twice in a row.
    if character_names.get(hwnd) != name:
        if _name_candidates.get(hwnd) != name:
            _name_candidates[hwnd] = name
            return
        print(f"MULTIBAR: game window {hwnd} is {name}.")
        character_names[hwnd] = name
        save_character_names()
    _name_candidates.pop(hwnd, None)


# The bars right of the CP / HP / MP / VP labels, from the CP label's top
# left: x from BAR_X[0] to BAR_X[1], rows BAR_ROWS below each label's top.
BAR_X = (-8, 145)
BAR_ROWS = range(2, 9)
_status_spot = {}  # game window -> its CP label's top left (client px), last found


def read_bar(hwnd, k=1):
    """How full status bar k is (0 CP, 1 HP, 2 MP), 0..1: the filled part is
    bright and coloured, the empty part dark. None if the status window isn't
    on screen. The game must be in front (it reads the screen)."""
    gx, gy, gw, gh = game_client_rect(hwnd)
    spot = _status_spot.get(hwnd)
    if spot:  # look where it was first: a small picture is quick
        x0, y0 = max(0, spot[0] - 30), max(0, spot[1] - 30)
        w, h, bgra = capture_region(gx + x0, gy + y0, 240, 110)
        found = find_status_labels(w, h, bgra)
        spot = (x0 + found[0][0], y0 + found[0][1]) if found else None
    if not spot:  # moved (or not found yet): the whole window
        w, h, bgra = capture_region(gx, gy, gw, gh)
        found = find_status_labels(w, h, bgra)
        if not found:
            _status_spot.pop(hwnd, None)
            return None
        spot = found[0]
    _status_spot[hwnd] = spot
    lx, ly = spot
    top = ly + k * STATUS_LABEL_PITCH
    w, h, bgra = capture_region(gx + lx + BAR_X[0], gy + top, BAR_X[1] - BAR_X[0] + 1, BAR_ROWS[-1] + 1)
    last = -1
    for x in range(w):
        filled = 0
        for y in BAR_ROWS:
            i = (y * w + x) * 4
            b, g, r = bgra[i], bgra[i + 1], bgra[i + 2]
            filled += max(r, g, b) > 110 and max(r, g, b) - min(r, g, b) > 70
        if filled >= 2:
            last = x
    return (last + 1) / w


async def _target_ocr_async(stop_event):
    try:
        engine = create_ocr_engine()
    except ImportError as e:
        import site
        print(f"Target OCR disabled: the winrt packages can't be loaded ({e}). "
              f"Looked in: {[p for p in sys.path if 'site-packages' in p]}; "
              f"your user packages are in {site.getusersitepackages()} "
              "(see the top of this file).")
        ocr_status.set("off: winrt missing")
        return
    if engine is None:
        print("Target OCR disabled: Windows has no OCR language installed.")
        ocr_status.set("off: no OCR language")
        return
    ocr_status.set("on")
    print(f"Reading the target window every {TARGET_OCR_INTERVAL_SECONDS:g}s "
          f"(OCR language: {engine.recognizer_language.language_tag}).")

    next_read = next_name_read = time.monotonic()
    previous_read = None
    while not stop_event.is_set():
        try:
            if time.monotonic() >= next_name_read or name_discovery.is_set():
                next_name_read = time.monotonic() + CHARACTER_NAME_INTERVAL_SECONDS
                await read_character_name(engine)
            front = user32.GetForegroundWindow()
            region = game_region(TARGET_REGION, TARGET_ANCHOR,
                                 front if front in game_windows() else None)
            lines = await ocr_lines(engine, *capture_region(*region, TARGET_OCR_SCALE))
            name = parse_target_name(lines)
            # Only accept a new name once two reads in a row agree, so a
            # one-off misread (e.g. "JU M p") is ignored.
            if name == previous_read and name != current_target.get():
                print(f"Target: {name}" if name else "Target: none")
                current_target.set(name)
            previous_read = name
        except OSError as e:
            print(f"Target OCR failed: {e}")
        next_read = max(next_read + TARGET_OCR_INTERVAL_SECONDS, time.monotonic())
        await asyncio.to_thread(stop_event.wait, next_read - time.monotonic())


def target_ocr_loop(stop_event):
    """Read the target name from the screen every TARGET_OCR_INTERVAL_SECONDS
    into current_target, until stop_event is set."""
    asyncio.run(_target_ocr_async(stop_event))


_mem_readers = {}  # game pid -> l2_reader.Reader (or False if it couldn't open)
_mem_readers_lock = threading.RLock()


def _mem_reader_for(pid):
    """A memory reader for game process `pid`, opened once and reused. None if
    it can't be opened (e.g. not running as administrator)."""
    with _mem_readers_lock:
        if pid in _mem_readers:
            return _mem_readers[pid] or None
        return _open_mem_reader(pid)


def _open_mem_reader(pid):
    try:
        tools = os.path.join(SCRIPT_DIR, "tools")
        if tools not in sys.path:
            sys.path.insert(0, tools)
        import l2_reader
        reader = l2_reader.Reader(pid)
        reader.open()
        reader.setup()
        _mem_readers[pid] = reader
        print(f"TARGET: reading the target from memory for process {pid}.")
        return reader
    except Exception as e:
        _mem_readers[pid] = False
        print(f"TARGET: can't read the target from memory for process {pid} "
              f"({e}) - the display falls back to OCR.")
        return None


def _set_target(name):
    """The current target for everything that asks (current_target): the
    Target display, the phone, Auto Walk's fight pause, Party Ress. Logged when
    it changes."""
    if name != current_target.get():
        print(f"Target: {name}" if name else "Target: none")
        current_target.set(name)


def target_memory_loop(stop_event):
    """The current target of the game in front, straight from its memory (no
    OCR): its template id and name into target_mem (the Target display) and its
    name into current_target. A new target counts as a target at once; its
    name follows when found (the first look-up of an object can take a moment)."""
    last_cid = None
    while not stop_event.is_set():
        try:
            front = user32.GetForegroundWindow()
            reader = _mem_reader_for(_window_pid(front)) if front in game_windows() else None
            if reader is None:
                target_mem.set(None)
                _set_target(None)
                last_cid = None
            elif reader.has_target():
                cid, kind = reader.target_cid(), reader.target_type()
                if cid != last_cid:  # a new target: it's there now, name or not
                    last_cid = cid
                    if not reader._cid_names.get((cid or 0) & 0xFFFFFFFF):
                        target_mem.set({"id": kind, "name": None})
                        _set_target(f"ID {kind}")
                try:
                    name = reader.target_name()  # cached per cid; scans on a new target
                except Exception:
                    name = None
                target_mem.set({"id": kind, "name": name})
                _set_target(name or f"ID {kind}")
            else:
                target_mem.set({"id": None})  # memory on, nothing selected
                _set_target(None)
                last_cid = None
        except Exception:
            target_mem.set(None)
            _set_target(None)
        stop_event.wait(TARGET_MEM_INTERVAL)


def player_watch_loop(stop_event):
    """Scan nearby players from memory and warn (beep + alert) when one on the
    watchlist (by cid) is within the warn distance. Names come from the user's
    cid->name list, not from memory/OCR."""
    import winsound
    were_near = set()
    while not stop_event.is_set():
        try:
            reader = _game_reader()  # the game window, not the focused one
            if reader is None or not watched_players:
                nearby_watched.set(None if reader is None else [])
            else:
                radius = watch_warn_dist.get() or WATCH_WARN_DEFAULT
                near = reader.players_near(radius=radius)
                hits = [(watched_players[str(info["cid"])], d)
                        for d, info in near if str(info["cid"]) in watched_players]
                hits.sort(key=lambda t: t[1])
                nearby_watched.set(hits)
                now_near = {name for name, _ in hits}
                for name, d in hits:  # beep once when a watched player newly arrives
                    if name not in were_near:
                        print(f"WATCH: {name} is {d:.0f} units away!")
                        try:
                            winsound.Beep(880, 250)
                        except Exception:
                            pass
                were_near = now_near
        except Exception:
            pass
        stop_event.wait(PLAYER_WATCH_INTERVAL)


def _game_reader():
    """A memory reader for the game window, found by the last-known game window
    (NOT the focused window) - so it still works when the helper has focus, e.g.
    while you click Add in the Watch window. The target stays set in the game's
    memory even when the game isn't in front."""
    hwnd = game_window.get()
    wins = game_windows()
    if not (hwnd and hwnd in wins):
        hwnd = wins[0] if wins else None
    return _mem_reader_for(_window_pid(hwnd)) if hwnd else None


def watch_add_target():
    """Read the currently targeted player's cid from memory. Returns (cid, dist)
    or None if the target isn't a player / memory is off."""
    try:
        reader = _game_reader()
        if reader is None:
            return None
        tp = reader.target_player()
        return (tp["cid"], tp["dist"]) if tp else None
    except Exception:
        return None


_item_names_cache = None
_item_names_lock = threading.Lock()


def _item_name_map():
    """{itemId: name} from the local cache l2_item_names.tsv next to this script
    (one line "id<TAB>name"). Loaded once and reused; {} if the file is missing."""
    global _item_names_cache
    with _item_names_lock:
        if _item_names_cache is None:
            m = {}
            try:
                with open(os.path.join(SCRIPT_DIR, "l2_item_names.tsv"), encoding="utf-8") as f:
                    for line in f:
                        p = line.rstrip("\n").split("\t", 1)
                        if len(p) == 2 and p[0].isdigit():
                            m[int(p[0])] = p[1]
            except Exception:
                pass
            _item_names_cache = m
        return _item_names_cache


# Visible-equipment ("paperdoll") slots on a player's actor object, as offsets
# from the actor address. Only the items DRAWN on the character live here
# (weapon, armour, cloak, circlet, boots); jewels, artifacts, talismans and the
# bag are never sent to your client for other players. What shows is the
# APPEARANCE - a class look or a costume can differ from the real item.
GEAR_SLOTS = ((0x698, "Weapon"), (0x69C, "Chest"), (0x6A0, "Sigil/Offhand"),
              (0x6A4, "Cloak"), (0x6AC, "Belt"), (0x6B0, "Circlet"), (0xB78, "Boots"))


def read_target_gear():
    """The current target's visible equipped items, as display lines. Reads the
    game's memory, so call it OFF the Tk thread. On demand only (never looped)."""
    reader = _game_reader()
    if reader is None:
        return ["Memory off - run the helper as administrator."]
    try:
        if not reader.has_target():
            return ["No target. Select a character in-game, then Read."]
        a = reader.target()
        if not a:
            return ["No target."]

        def rd(off):
            b = reader.read(a + off, 4)
            return struct.unpack("<I", b)[0] if b and len(b) == 4 else 0

        names = _item_name_map()
        lines = []
        for off, label in GEAR_SLOTS:
            w = rd(off)
            if 1 <= w <= 99999:
                lines.append(f"{label}: {names.get(w) or f'id {w} (newer - not in list)'}")
        circ = rd(0x6B0)
        if not lines and not (40000 <= circ <= 99999):
            return ["Target doesn't look like a player (or is out of range)."]
        return lines or ["Target has no visible gear."]
    except Exception as e:
        return [f"Couldn't read the target ({e})."]


def watch_add_name(name):
    """Resolve a player's object id from their name, so the Radar can watch them
    without targeting. Uses the named-radar map first (instant); falls back to a
    one-off memory scan. Returns the cid or None (not visible / memory off)."""
    try:
        with _object_names_lock:
            for cid, nm in object_names.items():
                if nm == name:
                    return cid
    except Exception:
        pass
    try:
        reader = _game_reader()
        if reader is None:
            return None
        return reader.cid_for_name(name)
    except Exception:
        return None


def named_radar_loop(stop_event):
    """While the Radar is open, keep a cid->name map of known objects fresh (a
    periodic read-only scan) and publish the nearby named list for the Radar.
    The scan is heavy, so it runs only when the Radar is open and only every
    NAME_MAP_INTERVAL seconds; the nearby list itself is cheap each tick."""
    global object_names
    last_scan = 0.0
    while not stop_event.is_set():
        try:
            if not radar_open.get():
                nearby_named_list.set(None)
            else:
                reader = _game_reader()
                if reader is None:
                    nearby_named_list.set(None)
                else:
                    now = time.monotonic()
                    if now - last_scan >= NAME_MAP_INTERVAL or not object_names:
                        m = reader.enumerate_names()
                        if m:
                            with _object_names_lock:
                                object_names = m
                            print(f"RADAR: named {len(m)} objects from memory.")
                        last_scan = now
                    with _object_names_lock:
                        snap = object_names
                    nearby_named_list.set(reader.nearby_named(snap, radius=RADAR_LIST_RADIUS))
        except Exception:
            pass
        stop_event.wait(PLAYER_WATCH_INTERVAL)


def name_from_memory(hwnd):
    """This game window's own character name straight from its memory (no OCR,
    no bringing it to the front), or None. Also records its cid->name so the
    Watch list can name the user's own characters without typing."""
    try:
        reader = _mem_reader_for(_window_pid(hwnd))
        if reader is None:
            return None
        name = reader.own_name()
        if not name:
            return None
        cid = reader.own_cid()
        if cid not in (None, 0, -1):
            known_character_cids[cid] = name
        return name
    except Exception:
        return None


def _process_exited(handle):
    """True if the process behind this open handle has ended."""
    code = wt.DWORD()
    return bool(handle) and bool(_k32.GetExitCodeProcess(handle, ctypes.byref(code))) \
        and code.value != 259  # STILL_ACTIVE


def forget_closed_games():
    """Drop everything kept for game windows that have closed and game
    processes that have ended, so a long session with clients restarting
    doesn't pile it up: their memory readers (each holds an open handle that
    keeps the ended process's record alive in Windows, plus its name cache),
    their last phone screenshot and preview, and their per-window notes."""
    with _mem_readers_lock:
        live_pids = {_window_pid(h) for h in game_windows()}
        for pid, reader in list(_mem_readers.items()):
            if pid in live_pids:
                continue
            if reader is False or reader.h is None or _process_exited(reader.h):
                _mem_readers.pop(pid, None)
                if reader:
                    reader.close()
                    print(f"MEMORY: game process {pid} has ended - its reader is closed.")
    changed = False
    for store in (character_names, _name_candidates, _status_spot, phone_shots, phone_previews):
        for hwnd in [h for h in list(store) if not _u32.IsWindow(h)]:
            store.pop(hwnd, None)
            changed = changed or store is character_names
    for hwnd in [h for h in list(_ress_cant_see) if not _u32.IsWindow(h)]:
        _ress_cant_see.discard(hwnd)
    if changed:
        save_character_names()


def name_memory_loop(stop_event):
    """Keep character_names filled from each game's memory, so the Multibar,
    SpamEdit, MirrorEdit and phone label every window by character without OCR
    or stealing focus. The front-bringing OCR discovery stays only as a fallback
    for windows memory can't read (e.g. the helper isn't elevated)."""
    next_forget = 0.0
    while not stop_event.is_set():
        try:
            if time.monotonic() >= next_forget:
                next_forget = time.monotonic() + 30
                forget_closed_games()
            changed = False
            for hwnd in game_windows():
                name = name_from_memory(hwnd)
                if name and character_names.get(hwnd) != name:
                    print(f"NAME: game window {hwnd} is {name} (from memory).")
                    character_names[hwnd] = name
                    _name_candidates.pop(hwnd, None)
                    changed = True
            if changed:
                save_character_names()
        except Exception:
            pass
        stop_event.wait(NAME_MEMORY_INTERVAL)


def start_background(target, name):
    """Run target(stop_event) in a background thread.
    Returns (thread, stop_event); call stop_event.set() to stop it."""
    stop_event = threading.Event()
    thread = threading.Thread(target=target, args=(stop_event,), name=name, daemon=True)
    thread.start()
    return thread, stop_event


GWL_EXSTYLE = -20
WS_EX_TOOLWINDOW = 0x00000080  # no taskbar button
user32.GetWindowThreadProcessId.argtypes = [wt.HWND, ctypes.POINTER(wt.DWORD)]
user32.GetWindowThreadProcessId.restype = wt.DWORD
user32.SetForegroundWindow.argtypes = [wt.HWND]
user32.BringWindowToTop.argtypes = [wt.HWND]
user32.AttachThreadInput.argtypes = [wt.DWORD, wt.DWORD, wt.BOOL]


def is_own_window(hwnd):
    """True if hwnd belongs to this program (the overlay windows, the console)."""
    if not hwnd:
        return False
    pid = wt.DWORD()
    user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
    return pid.value == os.getpid()


def activate_window(hwnd):
    """Bring hwnd to the front with keyboard focus. Windows only lets the
    program that's in front do that, so borrow its input queue for a moment."""
    if not hwnd:
        return
    front = user32.GetForegroundWindow()
    front_thread = user32.GetWindowThreadProcessId(front, None) if front else 0
    this_thread = ctypes.windll.kernel32.GetCurrentThreadId()
    attached = bool(front_thread) and front_thread != this_thread and \
        user32.AttachThreadInput(front_thread, this_thread, True)
    try:
        user32.BringWindowToTop(hwnd)
        user32.SetForegroundWindow(hwnd)
    finally:
        if attached:
            user32.AttachThreadInput(front_thread, this_thread, False)
user32.GetParent.restype = wt.HWND
user32.GetParent.argtypes = [wt.HWND]
user32.GetWindowLongPtrW.restype = ctypes.c_ssize_t
user32.GetWindowLongPtrW.argtypes = [wt.HWND, ctypes.c_int]
user32.SetWindowLongPtrW.restype = ctypes.c_ssize_t
user32.SetWindowLongPtrW.argtypes = [wt.HWND, ctypes.c_int, ctypes.c_ssize_t]


def keyboard_input(flags, vk=0, scan=0):
    inp = INPUT(type=INPUT_KEYBOARD)
    inp.u.ki = KEYBDINPUT(vk, scan, flags, 0, 0)
    return inp


def send_inputs(inputs):
    array = (INPUT * len(inputs))(*inputs)
    if user32.SendInput(len(inputs), array, ctypes.sizeof(INPUT)) != len(inputs):
        print(f"SendInput failed (error {ctypes.GetLastError()})")


def scan_code(vk):
    return user32.MapVirtualKeyW(vk, MAPVK_VK_TO_VSC)


def key_event(vk, up=False):
    """One key going down or up, sent as a hardware scan code (like Chrome
    Remote Desktop does), which games that read the keyboard directly see."""
    flags = KEYEVENTF_SCANCODE | (KEYEVENTF_KEYUP if up else 0)
    return keyboard_input(flags, vk=vk, scan=scan_code(vk))


def tap_keys(modifiers, vk):
    """Hold the modifier keys, press and release vk, release the modifiers,
    with a short pause between events so games polling the keyboard see them."""
    for event in ([key_event(m) for m in modifiers] + [key_event(vk), key_event(vk, up=True)]
                  + [key_event(m, up=True) for m in reversed(modifiers)]):
        send_inputs([event])
        time.sleep(INVITE_KEY_DELAY_SECONDS)


def type_text(text):
    """Type text into the focused window key by key, using the scan codes of
    the current keyboard layout. Characters not on the layout are sent as
    Unicode instead (which some games ignore)."""
    for char in text:
        result = user32.VkKeyScanW(ord(char))
        if result == -1:
            unit = ord(char)
            send_inputs([keyboard_input(KEYEVENTF_UNICODE, scan=unit),
                         keyboard_input(KEYEVENTF_UNICODE | KEYEVENTF_KEYUP, scan=unit)])
            time.sleep(INVITE_KEY_DELAY_SECONDS)
            continue
        vk, flags = result & 0xFF, (result >> 8) & 0xFF
        modifiers = ([VK_SHIFT] if flags & 1 else []) + ([VK_CONTROL] if flags & 2 else []) \
            + ([VK_MENU] if flags & 4 else [])
        tap_keys(modifiers, vk)


def press_key(vk):
    """Press and release one key, as a hardware scan code."""
    tap_keys([], vk)


_typing_lock = threading.Lock()


def message_lines(name):
    """The lines INVITE_MESSAGES[name] types right now."""
    message = INVITE_MESSAGES[name]
    if "line_per_cp_name" in message:
        template = message["line_per_cp_name"]
        return [template.replace("{name}", n) for n in cp_names.get() if n]
    return list(message.get("lines", []))


def wait_for_keys_released(timeout=3.0):
    """Wait until Shift, Ctrl and Alt are up, so a modifier key still being
    held doesn't turn the typed Enter into Shift+Enter."""
    end = time.monotonic() + timeout
    while any(is_down(vk) for vk in (VK_SHIFT, VK_CONTROL, VK_MENU)):
        if time.monotonic() > end:
            break
        time.sleep(0.02)


def _wait_for_game_in_front(timeout=15.0):
    """Wait until the game is the window in front (e.g. once the pointer has
    left the overlay, which takes the front while you hover over it).
    Returns False if it isn't within `timeout` seconds."""
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        game = game_window.get()
        if game and user32.GetForegroundWindow() == game:
            return True
        time.sleep(0.1)
    return False


def _type_message(name, lines):
    delay = INVITE_MESSAGES[name]["delay_seconds"]
    was_active, _ = clicker_state.snapshot()
    clicker_state.pause()  # random clicks would move focus away from the chat
    try:
        wait_for_keys_released()
        print(f"INVITE {name}: typing {len(lines)} line(s), {delay:g}s apart...")
        for i, line in enumerate(lines):
            if i:
                time.sleep(delay)
            if not _wait_for_game_in_front():
                print(f"INVITE {name}: the game isn't in front - stopped, so the text "
                      "doesn't go to another window.")
                return
            print(f"INVITE {name}: {line}")
            if INVITE_OPEN_CHAT_WITH_ENTER:
                press_key(VK_RETURN)
                time.sleep(INVITE_CHAT_OPEN_DELAY_SECONDS)
            type_text(line)
            if INVITE_PRESS_ENTER:
                press_key(VK_RETURN)
        print(f"INVITE {name}: done.")
    finally:
        if was_active:
            clicker_state.toggle()  # resume clicking
        _typing_lock.release()


def start_invite(name):
    """Type INVITE_MESSAGES[name] in a background thread, unless a message
    is already being typed."""
    lines = message_lines(name)
    if not lines:
        if "line_per_cp_name" in INVITE_MESSAGES[name]:
            print(f"INVITE {name}: no names saved - fill them in with EDIT CP.")
        else:
            print(f"INVITE {name}: no text set yet (INVITE_MESSAGES at the top of the file).")
        return
    if not _typing_lock.acquire(blocking=False):
        print(f"INVITE {name}: still typing the previous message - ignored.")
        return
    threading.Thread(target=_type_message, args=(name, lines), name=f"invite-{name}",
                     daemon=True).start()


def invite_cp():
    """INVITE CP overlay button."""
    start_invite("CP")


def invite_cq():
    """INVITE CQ overlay button."""
    start_invite("CQ")


user32.GetForegroundWindow.restype = wt.HWND

spam_on = threading.Event()  # set while SPAM is turned on
spam_window = LatestValue()  # the window SPAM sends keys to
spam_editor_open = threading.Event()  # set while the SPAMEDIT window is open
SPAM_SLOTS = 10


def spam_key_vk(key):
    """Virtual-key code for a SPAMEDIT key: one character ("1", "q") or
    F1-F12. None if it isn't a key we can press."""
    key = key.strip()
    m = re.fullmatch(r"[Ff]([1-9]|1[0-2])", key)
    if m:
        return 0x6F + int(m.group(1))  # VK_F1 = 0x70
    if len(key) == 1:
        code = user32.VkKeyScanW(ord(key))
        if code != -1 and code & 0xFF != 0xFF:
            return code & 0xFF
    return None


def parse_key_list(text):
    """Keys typed for a minimized window: "1 2 3", "1,2,F1" or "1234567890"
    (each character a key). Returns (virtual-key codes, all understood)."""
    vks, ok = [], True
    for token in re.split(r"[\s,;]+", text.strip()):
        if not token:
            continue
        parts = [token] if re.fullmatch(r"[Ff]\d{1,2}", token) else list(token)
        for part in parts:
            vk = spam_key_vk(part)
            if vk is None:
                ok = False
            else:
                vks.append(vk)
    return vks, ok


def load_spam_settings():
    """{"keys": [SPAM_SLOTS keys, "" = skipped], "interval_ms": int,
    "windows": {character name: {"on": bool, "keys": "1 2 3"}}} - "windows"
    are the keys spammed into each minimized game (set in SPAMEDIT)."""
    settings = {"keys": list(SPAM_KEYS), "interval_ms": round(SPAM_INTERVAL_SECONDS * 1000),
                "windows": {}}
    try:
        with open(SPAM_SETTINGS_PATH, encoding="utf-8") as f:
            saved = json.load(f)
        keys = [str(k) for k in saved.get("keys", [])][:SPAM_SLOTS]
        settings["keys"] = keys + [""] * (SPAM_SLOTS - len(keys))
        settings["interval_ms"] = min(SPAM_MAX_INTERVAL_MS, max(
            SPAM_MIN_INTERVAL_MS, int(saved.get("interval_ms", settings["interval_ms"]))))
        windows = saved.get("windows", {})
        if isinstance(windows, dict):
            settings["windows"] = {str(name): {"on": bool(w.get("on")), "keys": str(w.get("keys", ""))}
                                   for name, w in windows.items() if isinstance(w, dict)}
    except FileNotFoundError:
        pass
    except (OSError, ValueError, TypeError, AttributeError) as e:
        print(f"SPAMEDIT: could not read {SPAM_SETTINGS_PATH} ({e}) - using the defaults.")
    return settings


def save_spam_settings(settings):
    temp_path = SPAM_SETTINGS_PATH + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(settings, f, indent=1)
    os.replace(temp_path, SPAM_SETTINGS_PATH)


spam_settings = LatestValue()
spam_settings.set(load_spam_settings())


def spam():
    """SPAM overlay button: turn key spamming on or off."""
    if spam_on.is_set():
        spam_on.clear()
        print("SPAM: off.")
    else:
        # The overlay doesn't take focus, so the window in front is the game.
        spam_window.set(game_hwnd())
        spam_on.set()
        settings = spam_settings.get()
        print(f"SPAM: on - pressing {' '.join(k for k in settings['keys'] if k) or 'nothing'} "
              f"every {settings['interval_ms']} ms.")


mirror_on = threading.Event()  # set while MIRROR is turned on
mirror_window = LatestValue()  # the main game: keys pressed in it are copied
mirror_editor_open = threading.Event()  # set while the MIRROREDIT window is open


def load_mirror_settings():
    """{"keys": "1 2 F1", "windows": {character name: {"on": copy to it?, "skip": "Z"}},
    "healer": character name or "", "ress_key": "F1" or ""} (set in MIRROREDIT)."""
    settings = {"keys": MIRROR_KEYS, "windows": {}, "healer": "", "ress_key": ""}
    try:
        with open(MIRROR_SETTINGS_PATH, encoding="utf-8") as f:
            saved = json.load(f)
        settings["keys"] = str(saved.get("keys", MIRROR_KEYS))
        settings["healer"] = str(saved.get("healer", ""))
        settings["ress_key"] = str(saved.get("ress_key", ""))
        windows = saved.get("windows", {})
        if isinstance(windows, dict):
            settings["windows"] = {str(name): {"on": bool(w.get("on")), "skip": str(w.get("skip", ""))}
                                   for name, w in windows.items() if isinstance(w, dict)}
    except FileNotFoundError:
        pass
    except (OSError, ValueError, TypeError, AttributeError) as e:
        print(f"MIRROREDIT: could not read {MIRROR_SETTINGS_PATH} ({e}) - using the defaults.")
    return settings


def save_mirror_settings(settings):
    temp_path = MIRROR_SETTINGS_PATH + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(settings, f, indent=1)
    os.replace(temp_path, MIRROR_SETTINGS_PATH)


mirror_settings = LatestValue()
mirror_settings.set(load_mirror_settings())


def mirror_followers(main):
    """The open games ticked in MIRROREDIT, other than the main one."""
    windows = mirror_settings.get()["windows"]
    return [hwnd for hwnd in game_windows()
            if hwnd != main and windows.get(character_names.get(hwnd) or "", {}).get("on")]


def mirror_skip_keys(hwnd):
    """The keys this character doesn't copy (e.g. Z on a healer)."""
    entry = mirror_settings.get()["windows"].get(character_names.get(hwnd) or "", {})
    return set(parse_key_list(entry.get("skip", ""))[0])


def mirror():
    """MIRROR: turn copying keys from the game in front on or off."""
    if mirror_on.is_set():
        mirror_on.clear()
        print("MIRROR: off.")
        return
    main = game_hwnd()
    if main not in game_windows():
        print("MIRROR: no game in front - not turned on.")
        return
    mirror_window.set(main)
    mirror_on.set()
    names = [character_names.get(h) for h in mirror_followers(main)]
    print(f"MIRROR: on - copying from {character_names.get(main) or 'this game'} "
          f"to {', '.join(names) or 'nobody yet'}.")


def spam_keys_in(hwnd):
    """The keys Spam is pressing by itself in this window: those aren't yours to copy."""
    if not spam_on.is_set():
        return set()
    settings = spam_settings.get()
    if hwnd == spam_window.get():
        return {vk for vk in map(spam_key_vk, settings["keys"]) if vk is not None}
    entry = settings["windows"].get(character_names.get(hwnd) or "")
    return set(parse_key_list(entry["keys"])[0]) if entry and entry["on"] else set()


autowalk_on = threading.Event()  # set while AUTOWALK is turned on
autowalk_window = LatestValue()  # the window AUTOWALK walks in


def autowalk():
    """AUTOWALK overlay button: start or stop walking with AUTOWALK_KEYS."""
    if autowalk_on.is_set():
        autowalk_on.clear()
        print("AUTOWALK: off.")
    else:
        roam_on.clear()  # both walk with the same keys
        # The overlay doesn't take focus, so the window in front is the game.
        autowalk_window.set(game_hwnd())
        autowalk_on.set()
        print(f"AUTOWALK: on - walking with {AUTOWALK_KEYS[0].upper()}.")


def autowalk_loop(stop_event):
    """While AUTOWALK is on: hold the current key of AUTOWALK_KEYS (W, then
    A, then W again, ...). When you get a target, let go and wait at least
    AUTOWALK_TARGET_PAUSE seconds - longer if the target is still there -
    then walk on with the next key. Also lets go (without moving on to the
    next key) while another window is in front, an overlay window is being
    typed in, invites are being typed or a shop scan runs - and always on exit."""
    keys = [user32.VkKeyScanW(ord(k)) & 0xFF for k in AUTOWALK_KEYS]
    index = 0  # which key of AUTOWALK_KEYS we walk with
    holding = None  # the key currently held down, if any
    pause_until = None  # set while pausing for a target
    try:
        while not stop_event.is_set():
            if not autowalk_on.is_set():
                index, pause_until = 0, None  # next time, start again with W
            else:
                target = current_target.get()
                now = time.monotonic()
                if target and pause_until is None:
                    pause_until = now + AUTOWALK_TARGET_PAUSE
                    print(f"AUTOWALK: target {target} - pausing {AUTOWALK_TARGET_PAUSE:g} s")
                elif pause_until is not None and not target and now >= pause_until:
                    pause_until = None
                    index = (index + 1) % len(keys)
                    print(f"AUTOWALK: no target - walking with "
                          f"{AUTOWALK_KEYS[index].upper()}")
            want = None
            if (autowalk_on.is_set() and pause_until is None and not overlay_input_open()
                    and not _typing_lock.locked() and not scan_running.is_set()
                    and user32.GetForegroundWindow() == autowalk_window.get()):
                want = keys[index]
            if want != holding:
                if holding is not None:
                    send_inputs([key_event(holding, up=True)])
                if want is not None:
                    send_inputs([key_event(want)])
                holding = want
            stop_event.wait(0.05)
    finally:
        for vk in keys:
            send_inputs([key_event(vk, up=True)])
        autowalk_on.clear()


ress_on = threading.Event()  # set while A. RESS is turned on
ress_window = LatestValue()  # the window A. RESS watches
party_on = threading.Event()  # set while A. PARTY is turned on
party_window = LatestValue()  # the window A. PARTY watches


def auto_ress():
    """A. RESS overlay button: start or stop accepting resurrections."""
    if ress_on.is_set():
        ress_on.clear()
        print("A. RESS: off.")
    else:
        ress_window.set(game_hwnd())
        ress_on.set()
        print("A. RESS: on - will press OK on resurrection requests (in whichever game is in front).")


def auto_party():
    """A. PARTY overlay button: start or stop accepting party invitations."""
    if party_on.is_set():
        party_on.clear()
        print("A. PARTY: off.")
    else:
        party_window.set(game_hwnd())
        party_on.set()
        print("A. PARTY: on - will press OK on party invitations (in whichever game is in front).")


def _is_ok_green(r, g, b):
    """A dialog's OK button: dark green, about (45, 59, 29)."""
    return 45 <= g <= 85 and g >= r + 8 and g >= b + 10 and r <= 70


def _is_cancel_red(r, g, b):
    """A dialog's Cancel button: dark red, about (84, 37, 37)."""
    return 65 <= r <= 120 and r >= g + 30 and r >= b + 30


def find_dialog_ok(lines, pixel, is_question):
    """Screen point of the green OK button of a game Yes/No dialog whose
    question line matches is_question(text), or None. `lines` are OCR lines
    (text, x0, y0, x1, y1) in screen coordinates; pixel(x, y) gives the
    screen colour. OCR can't read the button labels, so the buttons are found
    by colour below the question - and only trusted as a pair: a green button
    with the red Cancel button right of it on the same row (grass or other
    green things behind the dialog can't fake that)."""
    question = next((ln for ln in lines if is_question(ln[0])), None)
    if not question:
        return None
    _, qx0, _, qx1, qy1 = question
    area = [(x, y) for y in range(qy1 + 10, qy1 + 140, 2) for x in range(qx0 - 80, qx1 + 80, 3)]
    reds = [(x, y) for x, y in area if _is_cancel_red(*pixel(x, y))]
    if len(reds) < 40:
        return None
    red_x = sum(x for x, _ in reds) // len(reds)
    red_y = sum(y for _, y in reds) // len(reds)
    greens = [(x, y) for x, y in area if abs(y - red_y) <= 12 and x < red_x - 40
              and _is_ok_green(*pixel(x, y))]
    if len(greens) < 40:
        return None
    return sum(x for x, _ in greens) // len(greens), sum(y for _, y in greens) // len(greens)


def find_ress_ok(lines, pixel):
    """OK of '... is attempting to do a resurrection ... XP. Accept?'."""
    return find_dialog_ok(lines, pixel, lambda t: "resurrection" in compact(t))


def _is_party_question(text):
    """'Do you accept NAME's party invitation? ...' - OCR can garble 'party'
    (seen: 'parW'), so it needs 'accept' and 'invitation', and other
    invitations (clan, alliance, friend) don't count."""
    c = compact(text)
    return ("accept" in c and "invitation" in c
            and not any(other in c for other in ("clan", "alliance", "friend")))


def find_party_ok(lines, pixel):
    """OK of 'Do you accept NAME's party invitation? (Item Distribution: ...)'."""
    return find_dialog_ok(lines, pixel, _is_party_question)


async def _dialog_ok_now(engine, area, anchor, window, find_ok):
    """Where the OK of that dialog is in the window now, or None."""
    x0, y0, w, h = game_region(area, anchor, window)
    lines = await ocr_region(engine, x0, y0, w, h, RESS_OCR_SCALE)
    _, _, bgra = capture_region(x0, y0, w, h)

    def pixel(x, y):
        if not (x0 <= x < x0 + w and y0 <= y < y0 + h):
            return 0, 0, 0
        i = ((y - y0) * w + (x - x0)) * 4
        return bgra[i + 2], bgra[i + 1], bgra[i]

    return find_ok(lines, pixel)


async def _auto_hunt_after_ress(engine, front, stop_event):
    """RESS_AUTO_HUNT_SECONDS after OK on a resurrection: press Z (Auto Hunt).
    Z turns it on or off, so only if the offer is gone (the OK worked: it
    isn't pressed again for the next try) and that game is still in front."""
    await asyncio.to_thread(stop_event.wait, RESS_AUTO_HUNT_SECONDS)
    if stop_event.is_set() or not ress_on.is_set():
        return
    if user32.GetForegroundWindow() != front:
        print("A. RESS: another window in front - Z not pressed.")
    elif await _dialog_ok_now(engine, RESS_REGION, RESS_ANCHOR, front, find_ress_ok):
        print("A. RESS: the offer is still there - Z not pressed.")
    else:
        with _typing_lock:  # (not into the chat line while /loc is being typed)
            send_inputs([key_event(PARTY_RESS_AUTO_HUNT_KEY), key_event(PARTY_RESS_AUTO_HUNT_KEY, up=True)])
        print("A. RESS: pressed Z (Auto Hunt).")


_ress_cant_see = set()  # background games A. RESS already said it can't see


async def _background_ress_ok(engine, hwnd):
    """Where the OK of a resurrection offer is in the picture of a game that
    isn't in front (picture coordinates), or None. The same checks as in front."""
    import numpy as np
    picture = await asyncio.to_thread(window_picture, hwnd)
    name = character_names.get(hwnd) or "a background game"
    image = None
    if picture:
        width, height, bgra = picture
        image = np.frombuffer(bgra, np.uint8).reshape(height, width, 4)
    if image is None or image[..., :3].max() < 8:  # (an all black picture: nothing to read)
        if hwnd not in _ress_cant_see:
            _ress_cant_see.add(hwnd)
            print(f"A. RESS: can't see {name} (minimized, or no picture from it) - "
                  "its offers wait until it's in front.")
        return None
    _ress_cant_see.discard(hwnd)
    gx, gy, _, _ = game_client_rect(hwnd)
    x0, y0, w, h = game_region(RESS_REGION, RESS_ANCHOR, hwnd)
    x0, y0 = x0 - gx, y0 - gy
    s = RESS_OCR_SCALE
    area = np.repeat(np.repeat(image[y0:y0 + h, x0:x0 + w], s, 0), s, 1)
    lines = [(text, x0 + a // s, y0 + b // s, x0 + c // s, y0 + d // s)
             for text, a, b, c, d in await ocr_boxes(engine, w * s, h * s, area.tobytes())]

    def pixel(x, y):
        if not (x0 <= x < x0 + w and y0 <= y < y0 + h):
            return 0, 0, 0
        return tuple(int(v) for v in image[y, x, 2::-1])

    return find_ress_ok(lines, pixel)


async def _accept_in_background(engine, hwnd, stop_event):
    """A. RESS for a game that isn't in front: OK on an offer, then Z if the
    offer went away. True if there was an offer."""
    ok = await _background_ress_ok(engine, hwnd)
    if not ok:
        return False
    name = character_names.get(hwnd) or "a background game"
    print(f"A. RESS: resurrection offered to {name} - pressing OK in the background.")
    await asyncio.to_thread(post_click, hwnd, *ok)
    await asyncio.to_thread(stop_event.wait, RESS_AUTO_HUNT_SECONDS)
    if stop_event.is_set() or not ress_on.is_set():
        return True
    if await _background_ress_ok(engine, hwnd):
        print(f"A. RESS: the offer to {name} is still there - Z not pressed.")
        return True
    with _typing_lock:  # (not into the chat line while /loc is being typed)
        post_keys([(hwnd, PARTY_RESS_AUTO_HUNT_KEY)])
    print(f"A. RESS: {name} accepted - pressed Z (Auto Hunt).")
    return True


async def _ress_async(stop_event):
    try:
        engine = create_ocr_engine()
    except ImportError:
        print("A. RESS disabled: the OCR packages can't be loaded.")
        return
    turn, retry_at = 0, {}  # whose turn among the background games; game -> next try
    watchers = [  # (toggle, its window, (area, anchor), finder, log name, what it accepts)
        (ress_on, ress_window, (RESS_REGION, RESS_ANCHOR), find_ress_ok,
         "A. RESS", "resurrection offered"),
        (party_on, party_window, (PARTY_REGION, PARTY_ANCHOR), find_party_ok,
         "A. PARTY", "party invitation"),
    ]
    while not stop_event.is_set():
        front = user32.GetForegroundWindow()
        clicked = False
        for on, window, (area, anchor), find_ok, name, what in watchers:
            if not on.is_set():
                continue
            # Any of the games in front (the window remembered when it was
            # turned on may be another program, or a game since closed).
            if front != window.get() and front not in game_windows():
                continue
            if on is ress_on and _autopilot_owns(front):
                continue  # the autopilot accepts (and restarts Auto Hunt) for its own game
            ok = await _dialog_ok_now(engine, area, anchor, front, find_ok)
            if ok:
                print(f"{name}: {what} - pressing OK at {ok}.")
                click(*ok)
                clicked = True
                if on is ress_on:
                    await _auto_hunt_after_ress(engine, front, stop_event)
                break
        # One background game a turn. P. Ress waits for the offer in its own way.
        others = ([h for h in game_windows() if h != front and not _autopilot_owns(h)]
                  if ress_on.is_set() else [])
        if others and not clicked and not party_ress_busy.is_set():
            turn += 1
            hwnd = others[turn % len(others)]
            if time.monotonic() >= retry_at.get(hwnd, 0.0):
                try:
                    clicked = await _accept_in_background(engine, hwnd, stop_event)
                except Exception as e:
                    print(f"A. RESS: couldn't look at a background game: {e}")
                if clicked:
                    retry_at[hwnd] = time.monotonic() + RESS_BACKGROUND_RETRY_SECONDS
        wait = RESS_AFTER_CLICK_SECONDS if clicked else RESS_CHECK_SECONDS
        await asyncio.to_thread(stop_event.wait, wait)


def ress_loop(stop_event):
    """While A. RESS / A. PARTY are on and the game is in front: press OK
    whenever a resurrection offer / party invitation dialog shows up."""
    try:
        asyncio.run(_ress_async(stop_event))
    finally:
        ress_on.clear()
        party_on.clear()


# PARTY RESS overlay button: while on, watch the party for a character of
# yours that died (its HP bar empty, in the party window - or the
# status window of the game in front). If the healer is alive: SPAM off,
# switch to the healer, click the dead character's name in the party window
# (target), click the resurrection skill (found on screen by its icon), switch
# to the dead character, press OK on the resurrection offer, press Z (Auto
# Hunt on again), SPAM on again as it was.
PARTY_RESS_SETTINGS_PATH = os.path.join(SCRIPT_DIR, "party_ress.json")  # {"healer": name}
PARTY_RESS_HEALER = "Thyme"  # the healer, unless party_ress.json says another
PARTY_RESS_CHECK_SECONDS = 1.0
PARTY_RESS_DEAD_READINGS = 2  # seen dead this many checks in a row: dead
PARTY_RESS_RETRY_SECONDS = 30  # wait this long before trying the same character again
PARTY_RESS_OFFER_SECONDS = 25  # how long to wait for the resurrection offer
PARTY_RESS_AUTO_HUNT_KEY = 0x5A  # Z: the game's Auto Hunt
PARTY_RESS_ICON_MATCH = 0.75
# Blessed Resurrection's icon (24x24 from its middle, the hotkey label left out).
PARTY_RESS_ICON_PNG = (
    "iVBORw0KGgoAAAANSUhEUgAAABgAAAAYCAIAAABvFaqvAAAFsklEQVR4nC1UW2wcVxn+5uzc9r72+hLHdtaJ2zhxEi6u"
    "RZyLesNESNRVqwJBvaA+Ae0DEhTRl9K+IPoAEhVColVRuTxBxBMVqCiQCqImxiRN1fiyGzsX7zrrvXi9l9mZOTNzzhl0"
    "1p2Ho3N0/vnO93/f///KS8/kbEqK2/qBrHfyIW1m7uHB8RPV9d9lRg8mB/xkXHcZ4vHHiHi0uP6ndv1iqWi7DbZ8J9jY"
    "ClstZLMIAugGCICdpgpgYICkEvI4ObOQGh4FoKkRzoVhTKX6v+3YZca6ts0MI4Lep2tytW25OjYI9+G7ICJMJ0MAna4N"
    "Ro+f/W3u6HccN3D8gVTiBdrcqG4uVjbXOxZ3aehxXyBMJjKTk5nZk7O+MBsdSmwHjBPT4IxJ7NrWWrteAhBPf2F47Hv7"
    "c68CKK8vFW9f6rTvOl1ud3nQiwSwvHJv//6h2YeOAyC7zQhAoxpjLHQ9AeD9P766+P5rYIjpc369WrqX39pc5MzzmeHY"
    "gWd7jKE/Ds6bZiz64cWrX3/6XFQ1VZdyqJ8lvEdqaN8DJ0697HtW0CqpZlbT3b33vSBgHuNMEAIixYSqIt2fyk3sl3uo"
    "cBmMODLxMGA+EBs9/NjtW5ekhBbVjUS1eNu2KcQxIrY53wAPhQhFCOoqg2njG88+ATNqJkzpl6lLeM2EkJlhdemCgnaP"
    "xIiU39qVMcaY73cQhlAUxkMvkNfPv/jcl+ZmOpb1lfnTyv8+ePO9d96JRSOjg0xRoEUj6bQmlB5zRbrLfMYZD8OIRAFn"
    "HHVL3p772rNTR6bXV/Pl7R3H9dSfvP77VNRP52JCyMwp5YRAI1IzF5IjD9geAgjhIfa4jOw7MHVkGkAiHfvbe//ZrXsq"
    "pTSd0nwEjjCjZpLQumdzrgjN0Cj3Q4EIwDkCAXABIfdRmOPjk1BNAB9duXkzL3Mnhq56ASwLh4/Pnvnyk64N1nuT+YFg"
    "EFySkoxCQCDgn1VQJpMF8K8PLv35L1cAPPfC08pf//DdRP9QMhUTYfLdt942FSubRSwGRYHagxAEREEQSlDGwLiaHZoa"
    "y+WWloprK/mnvrXwyONnatWC6jhe226Ut2/duLIIgKtIpRBQEBVQwIQkoqmImnAcyUVRRGFt9ZPr1xvtxGs//XF2qH+7"
    "XKltVdRC3vn7xQ+lwRr64vA1EXWCiKJHGPyeUSKEH8CD0mtwUFd0g3it6X7/hy+OjGZufnxZNtZOTVm59utuK/nzX7xd"
    "KpYB9CWwbyhIx4WuEjARhvA4TJOoumZbcmIEPmodFktEf/PuL6v1hqmyxauXQQxC27uZjPfWr34wcXBcaixCxxFdV+lS"
    "3vaN7bZRbxq7lrZTx937KGzh3g6qTbbw5FOVUil//UqrExw5Nmckx4nr+h61qWu/8fore45QnziO5tJIx0KjiVYLjTqa"
    "HVg2qINuR8ZslSvtZqNaLQ3vG/WoW6tskkq95XqtdrtkJNn58+d8xm1ftG3eskKHepTCCmD56LgQCgIhOPiZU5+jne7l"
    "q/mJ6TO6qRdu5ac/f1JNpjObdxq5Q7IuHv/q6QsX/hGGCo9EfGl4qGmchBHGETD4TBYXgJvLdwEEgbXwxHytXh3MDqdS"
    "A+rE+KGyWqhXWq67/ODRuaimOE4QUeEDuiqnqrs3xhgFYCSTfZn0zMzk8GD2mW8ugODTax9/ce5cfuOGOjI+VS4XIiph"
    "zK/cX58+8cC1/y4DSCXTj86fPX32VCyaABCLm5lMX1+6J2JX9sRKfrm5W0skRzrNhtVpqbrZF0vl6q1iv4Hm7vb8/Ow/"
    "/33t4UdO/+iVlw9PHpK/ydZl1KrH4hkE245rr61+uvrJupmMHDt+kCqZUFfBoQRWYWdn42dvvEkRnjp59OBYbrNYPf/8"
    "S7JEVbPVvE9iaea7pTtLw6PTKzc+KqzdOjA2cujIAdptedS/WxYTD07u1u//H0i4HkiaNdOoAAAAAElFTkSuQmCC"
)
party_ress_on = threading.Event()  # set while PARTY RESS is turned on
party_ress_busy = threading.Event()  # set while it's resurrecting someone


def party_ress_healer():
    try:
        with open(PARTY_RESS_SETTINGS_PATH, encoding="utf-8") as f:
            return str(json.load(f).get("healer") or PARTY_RESS_HEALER)
    except (OSError, ValueError, AttributeError):
        return PARTY_RESS_HEALER


def party_ress():
    """PARTY RESS overlay button: start or stop resurrecting the party."""
    if party_ress_on.is_set():
        party_ress_on.clear()
        print("PARTY RESS: off.")
    else:
        party_ress_on.set()
        print(f"PARTY RESS: on - if one of your characters dies, {party_ress_healer()} "
              "resurrects it.")


# ------------------------------------------------------------
# WhatsApp alerts: ask the WhatsApp bot (running next door on this PC) to send
# a message to the CP group when a party member dies. Who died is named from
# the CP list (party-window order). Config in whatsapp_alerts.json; the token
# must match the WhatsApp bot's config.js notify.token.
# ------------------------------------------------------------
WHATSAPP_ALERTS_PATH = os.path.join(SCRIPT_DIR, "whatsapp_alerts.json")
WHATSAPP_ALERTS_DEFAULT = {
    "enabled": False,
    "url": "http://127.0.0.1:8787/notify",
    "token": "",  # set in whatsapp_alerts.json (must match the bot's config.js notify.token)
    "cooldown_seconds": 60,
}
wa_alerts_settings = LatestValue()
wa_alerts_on = threading.Event()  # set while the WhatsApp toggle is on


def _load_wa_alerts_settings():
    data = dict(WHATSAPP_ALERTS_DEFAULT)
    try:
        with open(WHATSAPP_ALERTS_PATH, encoding="utf-8") as f:
            loaded = json.load(f)
        data.update({k: v for k, v in loaded.items() if k in WHATSAPP_ALERTS_DEFAULT})
    except (OSError, ValueError, AttributeError):
        pass
    return data


def save_wa_alerts_settings():
    temp_path = WHATSAPP_ALERTS_PATH + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(wa_alerts_settings.get(), f, indent=1)
    os.replace(temp_path, WHATSAPP_ALERTS_PATH)


wa_alerts_settings.set(_load_wa_alerts_settings())
if wa_alerts_settings.get().get("enabled"):
    wa_alerts_on.set()


def wa_alerts():
    """WhatsApp overlay toggle: alert the CP's WhatsApp group when a member dies."""
    s = dict(wa_alerts_settings.get())
    if wa_alerts_on.is_set():
        wa_alerts_on.clear()
        s["enabled"] = False
        print("WhatsApp: off.")
    else:
        wa_alerts_on.set()
        s["enabled"] = True
        print("WhatsApp: on - will message the CP group when a party member dies.")
    wa_alerts_settings.set(s)
    try:
        save_wa_alerts_settings()
    except OSError as e:
        print(f"WhatsApp: couldn't save settings: {e}")


def notify_whatsapp(text, private=False):
    """POST a message to the local WhatsApp bot (daemon thread, errors swallowed).
    private=True: to your own "Message yourself" chat, not the CP group - for
    anything others mustn't see (e.g. the phone link)."""
    s = wa_alerts_settings.get()
    url, token = s.get("url"), s.get("token")
    if not url or not token:
        return

    def _send():
        import urllib.request
        payload = {"token": token, "message": text}
        if private:
            payload["to"] = "me"
        body = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(
            url, data=body, headers={"Content-Type": "application/json"}, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=2.5) as resp:
                resp.read()
        except Exception as e:
            print(f"WhatsApp: couldn't reach the bot ({e}).")

    threading.Thread(target=_send, name="wa-notify", daemon=True).start()


# ------------------------------------------------------------
# Party-area calibration for the WhatsApp death alerts. The party window can be
# docked anywhere, and a dead member looks like a greyed-out slot, so we learn
# WHERE the party window is (once, with the party alive) and then watch only
# there. Region is stored relative to the game's client, in party_area.json.
# ------------------------------------------------------------
PARTY_AREA_PATH = os.path.join(SCRIPT_DIR, "party_area.json")
party_cal = LatestValue()  # {"dx","dy","w","h","col"} client-relative, or None


def _load_party_cal():
    try:
        with open(PARTY_AREA_PATH, encoding="utf-8") as f:
            c = json.load(f)
        if all(k in c for k in ("dx", "dy", "w", "h", "col")):
            return c
    except (OSError, ValueError, AttributeError, TypeError):
        pass
    return None


def save_party_cal():
    temp_path = PARTY_AREA_PATH + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(party_cal.get(), f, indent=1)
    os.replace(temp_path, PARTY_AREA_PATH)


party_cal.set(_load_party_cal())


def _find_party_members(bgra, w, h, col=None):
    """Two-pass party reader over a captured region (BGRA bytes, w x h).
    Returns members sorted top->bottom: [{"top","x0","hp","dead"}]. ALIVE pass:
    a bright-blue MP bar with a red HP (or gold CP) bar. DEAD pass: a dim/greyed
    blue MP bar with no red HP, at the party's bar column `col` (so empty noise
    elsewhere isn't read as a death). col None = derive it from the alive ones."""
    import numpy as np
    a = np.frombuffer(bgra, np.uint8).reshape(h, w, 4)[..., 2::-1].astype(np.int16)  # RGB
    r, g, b = a[..., 0], a[..., 1], a[..., 2]
    mx, mn = a.max(2), a.min(2)
    bright = (mx > 100) & (mx - mn > 60)
    blue_bright = bright & (b > r + 40)
    blue_dim = (b >= 45) & (b - r > 22) & (b - g > 12) & (mx <= 115)
    red = bright & (r > g + 50) & (r > b + 50) & (g < 110)
    gold = bright & (r > b + 60) & (g > b + 30) & ~red

    def run_end(mask, y, x0, width):
        if y < 0 or y >= h:
            return 0.0
        cols = np.flatnonzero(mask[y, x0:x0 + width])
        return (cols[-1] + 1) / width if cols.size else 0.0

    def bar_width(mask, y, x0):
        run = np.flatnonzero(mask[y, x0:x0 + 220])
        if run.size <= 1:
            return run.size
        return int(np.argmin(np.diff(run) == 1)) + 1 if not np.all(np.diff(run) == 1) else run.size

    alive, y = [], 1
    while y < h - 2:
        cols = np.flatnonzero(blue_bright[y])
        if cols.size >= 20 and not blue_bright[y - 1, cols[0]:cols[0] + 20].any():
            x0 = int(cols[0])
            wdt = max(bar_width(blue_bright, y, x0), 60)
            if run_end(red, y - 6, x0, wdt) > 0.15 or run_end(gold, y - 14, x0, wdt) > 0.15:
                alive.append({"top": y, "x0": x0, "hp": float(run_end(red, y - 6, x0, wdt)),
                              "dead": False})
                y += 6
                continue
        y += 1

    anchor = col if col is not None else (
        int(np.median([m["x0"] for m in alive])) if alive else None)

    dead, y = [], 1
    while y < h - 2:
        cols = np.flatnonzero(blue_dim[y])
        if cols.size >= 25 and not blue_dim[y - 1, cols[0]:cols[0] + 20].any():
            x0 = int(cols[0])
            wdt = max(bar_width(blue_dim, y, x0), 60)
            near_alive = any(abs(y - m["top"]) <= 10 for m in alive)
            same_col = (abs(x0 - anchor) <= 10) if anchor is not None else (x0 < w * 0.5)
            no_red = run_end(red, y - 6, x0, wdt) <= 0.10 and run_end(red, y, x0, wdt) <= 0.10
            if not near_alive and same_col and no_red:
                dead.append({"top": y, "x0": x0, "hp": 0.0, "dead": True})
                if anchor is None:
                    break  # no alive anchor: only the topmost slot is a real member
                y += 6
                continue
        y += 1

    return sorted(alive + dead, key=lambda m: m["top"]), anchor


def calibrate_party_area(hwnd):
    """Learn where the party window is from the game `hwnd` (party must be
    visible with at least one LIVING member). Saves the area. (ok, message)."""
    import numpy as np
    if not hwnd:
        return False, "No game window to read."
    shot = window_picture(hwnd)
    if shot is None:
        return False, "Couldn't read the game window (is it minimized?)."
    cw, ch, bgra = shot
    members, _ = _find_party_members(bgra, cw, ch)
    # Drop your OWN status bars (top-left, flush left before any portrait icon);
    # party-member bars sit to the right of each member's class icon.
    alive = [m for m in members if not m["dead"] and m["x0"] >= 35]
    if not alive:
        return False, ("Couldn't find the party - open the party window with living "
                       "members on screen, then try again.")
    # The party window is the largest group of bars sharing a column; on a tie
    # prefer the leftmost column (the party sits left of stray buff-icon colours).
    best, best_key = [], None
    for m in alive:
        group = [n for n in alive if abs(n["x0"] - m["x0"]) <= 8]
        gx = int(np.median([n["x0"] for n in group]))
        key = (len(group), -gx)
        if best_key is None or key > best_key:
            best, best_key = group, key
    alive = best
    tops = sorted(m["top"] for m in alive)
    col = int(np.median([m["x0"] for m in alive]))
    pitch = int(np.median(np.diff(tops))) if len(tops) > 1 else 56
    dx = max(0, col - 50)
    dy = max(0, tops[0] - pitch)  # room for a dead slot above the first living one
    rw = min(cw - dx, 380)
    rh = min(ch - dy, (tops[-1] - tops[0]) + pitch * 4 + 40)
    party_cal.set({"dx": dx, "dy": dy, "w": rw, "h": rh, "col": col - dx,
                   "char": character_names.get(hwnd) or ""})
    try:
        save_party_cal()
    except OSError as e:
        return False, f"Couldn't save the party area: {e}"
    return True, f"Party area set ({len(alive)} member(s) found)."


def _party_deaths_in_picture(bgra, w, h):
    """Members in the calibrated party area within a game picture (bgra, w x h):
    [{"top","x0","hp","dead"}] top->bottom, or None if not calibrated."""
    cal = party_cal.get()
    if not cal:
        return None
    import numpy as np
    a = np.frombuffer(bgra, np.uint8).reshape(h, w, 4)
    x0, y0 = cal["dx"], cal["dy"]
    x1, y1 = min(w, x0 + cal["w"]), min(h, y0 + cal["h"])
    if x1 - x0 < 20 or y1 - y0 < 20:
        return None
    sub = a[y0:y1, x0:x1].tobytes()
    members, _ = _find_party_members(sub, x1 - x0, y1 - y0, col=cal["col"])
    return members


def _own_hp_in_picture(bgra, w, h):
    """The main character's own HP (0..1) from the status window in a game
    picture, or None if the status window isn't found. Mirrors read_bar(.,1)."""
    found = find_status_labels(w, h, bgra)
    if not found:
        return None
    return _hp_bar_at(bgra, w, h, *found[0])


def _hp_bar_at(bgra, w, h, lx, ly):
    """The HP bar's fill (0..1) for a status window whose labels are at
    (lx, ly) in the picture, or None if the bar would be off the picture."""
    top = ly + STATUS_LABEL_PITCH  # k=1: the HP bar
    bx = lx + BAR_X[0]
    bw = BAR_X[1] - BAR_X[0] + 1
    if bx < 0 or top < 0 or bx + bw > w or top + BAR_ROWS[-1] >= h:
        return None
    last = -1
    for x in range(bw):
        filled = 0
        for yy in BAR_ROWS:
            i = ((top + yy) * w + (bx + x)) * 4
            b, g, r = bgra[i], bgra[i + 1], bgra[i + 2]
            if max(r, g, b) > 110 and max(r, g, b) - min(r, g, b) > 70:
                filled += 1
        if filled >= 2:
            last = x
    return (last + 1) / bw


def party_game_hwnd():
    """The game to read the party from: the one calibration was done on (matched
    by character name), else the game in front, else the overlay's current game."""
    cal = party_cal.get()
    if cal and cal.get("char"):
        hwnd = _window_of(cal["char"])
        if hwnd:
            return hwnd
    front = user32.GetForegroundWindow()
    if front in game_windows():
        return front
    g = game_hwnd()
    return g if g in game_windows() else (game_windows()[0] if game_windows() else None)


def set_party_area():
    """Overlay button: calibrate the party area from the current game."""
    ok, msg = calibrate_party_area(party_game_hwnd())
    print(f"WhatsApp party area: {msg}")
    return ok, msg


def read_party(hwnd):
    """The party window's members in game window hwnd (it must be in front):
    [{"cp", "hp": 0..1, "name_at": (x, y) screen point of the name}]. Each
    member is found by its bars: gold CP, red HP and blue MP, 8 px apart."""
    import numpy as np
    gx, gy, gw, gh = game_client_rect(hwnd)
    w, h = min(gw, 480), gh * 3 // 4
    _, _, bgra = capture_region(gx, gy, w, h)
    a = np.frombuffer(bgra, np.uint8).reshape(h, w, 4)[..., 2::-1].astype(np.int16)  # RGB
    r, g, b = a[..., 0], a[..., 1], a[..., 2]
    bright = (a.max(2) > 100) & (a.max(2) - a.min(2) > 60)
    blue, red = bright & (b > r + 40), bright & (r > g + 50) & (r > b + 50) & (g < 110)
    gold = bright & (r > b + 60) & (g > b + 30) & ~red

    def run_end(mask, y, x0, width):
        """How far the bar in row y is filled, 0..1 (its rightmost lit pixel)."""
        cols = np.flatnonzero(mask[y, x0:x0 + width])
        return (cols[-1] + 1) / width if cols.size else 0.0

    read_bar(hwnd, 1)  # where the status window is (its MP bar is no party member)
    status = _status_spot.get(hwnd)
    members, y = [], 20
    while y < h - 6:
        cols = np.flatnonzero(blue[y])
        # The top row of an MP bar: a long blue run with no blue right above.
        if cols.size >= 20 and not blue[y - 1, cols[0]:cols[0] + 20].any():
            x0 = int(cols[0])
            near_status = status and abs(x0 - status[0]) < 40 and 0 <= y - status[1] < 60
            # A real member slot also has a coloured HP (red) or CP (gold) bar; a
            # bare blue run (terrain, chat, other UI) is not a member - skip it,
            # so empty noise below the party window isn't read as a dead member.
            has_bar = (run_end(red, y - 6, x0, 60) > 0.15
                       or run_end(gold, y - 14, x0, 60) > 0.15)
            if not near_status and has_bar:
                members.append({"x0": x0, "top": y})
            y += 6
        else:
            y += 1
    # A dead member's entry is greyed out: its bars dim (the MP bar dark
    # blue). Those count only where the other members' bars start.
    starts = {m["x0"] for m in members}
    dim_blue = (b >= 50) & (b - r > 30) & (b - g > 15)
    for y in range(20, h - 6):
        cols = np.flatnonzero(dim_blue[y])
        if cols.size >= 60 and not dim_blue[y - 1, cols[0]:cols[0] + 20].any() \
                and any(abs(int(cols[0]) - x) <= 2 for x in starts) \
                and all(abs(y - m["top"]) > 10 for m in members):
            x0 = min(starts, key=lambda x: abs(x - int(cols[0])))
            members.append({"x0": x0, "top": y - 1, "dim": True})  # its dim top row shows a row late
    members.sort(key=lambda m: m["top"])
    # The bars' full length: the longest MP bar starting at the same place
    # (players' and summons' bars differ).
    widths = {}
    for m in members:
        cols = np.flatnonzero(blue[m["top"] + 2, m["x0"]:m["x0"] + 220])
        n = int(np.argmin(np.diff(cols) == 1)) + 1 if cols.size > 1 and not np.all(np.diff(cols) == 1) \
            else cols.size
        widths[m["x0"]] = max(widths.get(m["x0"], 0), n)
    out = []
    for m in members:
        x0, top, width = m["x0"], m["top"], max(widths[m["x0"]], 60)
        dim = m.get("dim", False)
        out.append({"cp": 0.0 if dim else float(run_end(gold, top - 14, x0, width)),
                    "hp": 0.0 if dim else float(run_end(red, top - 6, x0, width)), "dim": dim,
                    "name_at": (gx + x0 + 8, gy + top - 30),
                    "name_box": (gx + x0 - 32, gy + top - 40, width + 40, 20)})
    return out


async def _party_names(engine, members, known):
    """Each member's name (the line above its bars) into m["name"]: the one of
    `known` (your characters' names) it reads as, or "". The chat shows through
    the party window, so the name is read a few ways - its bright pixels
    only (white names; white or yellow: the party leader) - and the read
    words are only compared with the names it can be."""
    import numpy as np
    for m in members:
        x, y, w, h = m["name_box"]
        _, _, bgra = capture_region(x, y, w, h)
        a = np.frombuffer(bgra, np.uint8).reshape(h, w, 4)[..., 2::-1].astype(np.int16)
        white = (a.min(2) >= 95) & (a.max(2) >= 170)
        yellow = (a[..., 0] >= 170) & (a[..., 1] >= 120) & (a[..., 2] < a[..., 1])
        grey = a.max(2) - a.min(2)  # a dead member's name is dim grey
        masks = [(a.max(2) >= 75) & (grey <= 20), (a.max(2) >= 80) & (grey <= 30)] if m.get("dim") \
            else [white, white | yellow]
        words = []
        for mask in masks:
            grey = np.where(mask, 255, 0).astype(np.uint8)
            big = np.repeat(np.repeat(grey, 3, 0), 3, 1)
            pixels = np.repeat(big[..., None], 4, 2).tobytes()
            for text, *_ in await ocr_boxes(engine, w * 3, h * 3, pixels):
                words += [re.sub(r"\W", "", word) for word in text.split()]
        best = max(((difflib_ratio(word, n), n) for word in words for n in known), default=(0, ""))
        m["name"] = best[1] if best[0] >= 0.7 else ""
        m["read"] = words


def difflib_ratio(a, b):
    import difflib
    return difflib.SequenceMatcher(None, compact(a), compact(b)).ratio()


def _same_name(read, name):
    """An OCR'd name and a character name: equal, or nearly (a letter lost)."""
    return bool(compact(read)) and bool(compact(name)) and difflib_ratio(read, name) >= 0.8


def _your_names():
    return [n for n in (character_names.get(h) for h in game_windows()) if n]


def _window_of(name):
    """Your game window whose character has this name, or None."""
    return next((h for h in game_windows() if _same_name(character_names.get(h) or "", name)), None)


def find_party_ress_icon(hwnd):
    """Screen centre of the resurrection skill's icon on hwnd's skill bars, or None."""
    import cv2
    import numpy as np
    if not hasattr(find_party_ress_icon, "template"):
        png = np.frombuffer(base64.b64decode("".join(PARTY_RESS_ICON_PNG)), np.uint8)
        find_party_ress_icon.template = cv2.imdecode(png, cv2.IMREAD_GRAYSCALE)
    t = find_party_ress_icon.template
    gx, gy, gw, gh = game_client_rect(hwnd)
    top = gh // 2  # the skill bars are in the lower half
    w, h, bgra = capture_region(gx, gy + top, gw, gh - top)
    grey = cv2.cvtColor(np.frombuffer(bgra, np.uint8).reshape(h, w, 4), cv2.COLOR_BGRA2GRAY)
    _, best, _, (x, y) = cv2.minMaxLoc(cv2.matchTemplate(grey, t, cv2.TM_CCOEFF_NORMED))
    if best < PARTY_RESS_ICON_MATCH:
        return None
    return gx + x + t.shape[1] // 2, gy + top + y + t.shape[0] // 2


async def _dead_characters(engine, front, healer):
    """Your characters that look dead from the game in front, and whether the
    healer is alive: (set of names, healer alive or None if not seen).
    Dead = the HP bar empty (the CP bar can stay full)."""
    dead, healer_alive = set(), None
    me = character_names.get(front) or ""
    hp = read_bar(front, 1)
    if hp is not None:
        if hp <= 0.01:
            dead.add(me)
        if _same_name(me, healer):
            healer_alive = hp > 0.01
    members = read_party(front)
    if any(m["hp"] <= 0.01 for m in members):
        # Only read the names when it matters.
        await _party_names(engine, members, set(_your_names()) | {healer})
        for m in members:
            if _same_name(m["name"], healer):
                healer_alive = m["hp"] > 0.01
            elif m["hp"] <= 0.01 and _window_of(m["name"]):
                dead.add(character_names.get(_window_of(m["name"])))
    return {n for n in dead if n}, healer_alive


async def _resurrect(engine, name, dead_hwnd, healer, healer_hwnd):
    """The whole resurrection, start to end. True if it was accepted."""
    loop_sleep = lambda s: asyncio.to_thread(time.sleep, s)
    was_spam, spam_target = spam_on.is_set(), spam_window.get()
    spam_on.clear()
    print(f"PARTY RESS: {name} died - SPAM off, switching to {healer}.")
    try:
        switch_to_game(healer_hwnd)
        await loop_sleep(1.0)
        if user32.GetForegroundWindow() != healer_hwnd:
            print(f"PARTY RESS: {healer}'s game didn't come to the front - giving up.")
            return False
        members = read_party(healer_hwnd)
        await _party_names(engine, members, [name])
        member = next((m for m in members if m["name"] == name), None)
        if not member:
            print(f"PARTY RESS: can't find {name} in {healer}'s party window "
                  f"(read: {', '.join(' '.join(m['read']) for m in members) or 'nothing'}) - giving up.")
            return False
        # Retaliate may hold Ctrl - a Ctrl+click would attack the name clicked.
        send_inputs([key_event(VK_LCONTROL, up=True)])
        for _ in range(2):  # click the name, then make sure it's the target
            click(*member["name_at"])
            for _ in range(10):
                await loop_sleep(0.3)
                if _same_name(current_target.get() or "", name):
                    break
            else:
                continue
            break
        else:
            if target_mem.get() is not None:  # memory could read it: it really isn't them
                print(f"PARTY RESS: clicked {name} in the party window, but the target is "
                      f"{current_target.get() or 'nothing'} - giving up.")
                return False
        icon = find_party_ress_icon(healer_hwnd)
        if not icon:
            print(f"PARTY RESS: can't see the resurrection skill on {healer}'s skill bars - giving up.")
            return False
        print(f"PARTY RESS: {healer} targets {name} and casts the resurrection.")
        click(*icon)
        await loop_sleep(1.0)
        if _autopilot_owns(dead_hwnd):
            # The autopilot accepts the offer and starts Auto Hunt itself, in
            # the background - pressing OK/Z here too would switch Auto Hunt
            # back off (its key toggles).
            print(f"PARTY RESS: {name} is on Autopilot - it accepts and restarts Auto Hunt itself.")
            return True
        switch_to_game(dead_hwnd)
        await loop_sleep(1.0)
        deadline = time.monotonic() + PARTY_RESS_OFFER_SECONDS
        while time.monotonic() < deadline:
            if user32.GetForegroundWindow() == dead_hwnd:
                x0, y0, w, h = game_region(RESS_REGION, RESS_ANCHOR, dead_hwnd)
                lines = await ocr_region(engine, x0, y0, w, h, RESS_OCR_SCALE)
                _, _, bgra = capture_region(x0, y0, w, h)

                def pixel(x, y):
                    if not (x0 <= x < x0 + w and y0 <= y < y0 + h):
                        return 0, 0, 0
                    i = ((y - y0) * w + (x - x0)) * 4
                    return bgra[i + 2], bgra[i + 1], bgra[i]

                ok = find_ress_ok(lines, pixel)
                if ok:
                    print(f"PARTY RESS: {name} accepts the resurrection.")
                    click(*ok)
                    await loop_sleep(2.0)
                    if user32.GetForegroundWindow() == dead_hwnd:
                        send_inputs([key_event(PARTY_RESS_AUTO_HUNT_KEY),
                                     key_event(PARTY_RESS_AUTO_HUNT_KEY, up=True)])
                        print(f"PARTY RESS: {name} - pressed Z (Auto Hunt).")
                    return True
            await loop_sleep(1.0)
        print(f"PARTY RESS: no resurrection offer came for {name} in "
              f"{PARTY_RESS_OFFER_SECONDS} s.")
        return False
    finally:
        if was_spam:
            spam_window.set(spam_target)
            spam_on.set()
            print("PARTY RESS: SPAM on again.")


async def _party_ress_async(stop_event):
    try:
        engine = create_ocr_engine()
    except ImportError:
        print("PARTY RESS disabled: the OCR packages can't be loaded.")
        return
    seen = {}  # name -> checks in a row it looked dead
    tried = {}  # name -> time.monotonic() of the last try
    while not stop_event.is_set():
        await asyncio.to_thread(stop_event.wait, PARTY_RESS_CHECK_SECONDS)
        front = user32.GetForegroundWindow()
        if not party_ress_on.is_set() or front not in game_windows():
            seen.clear()
            continue
        healer = party_ress_healer()
        try:
            dead, healer_alive = await _dead_characters(engine, front, healer)
        except Exception as e:
            print(f"PARTY RESS: couldn't read the party: {e}")
            continue
        seen = {n: seen.get(n, 0) + 1 for n in dead}
        for name, count in seen.items():
            if count < PARTY_RESS_DEAD_READINGS or time.monotonic() - tried.get(name, -1e9) < PARTY_RESS_RETRY_SECONDS:
                continue
            tried[name] = time.monotonic()
            healer_hwnd, dead_hwnd = _window_of(healer), _window_of(name)
            if _same_name(name, healer) or healer_alive is False:
                print(f"PARTY RESS: {name} died, but {healer} is dead too - nothing to do.")
            elif not healer_hwnd:
                print(f"PARTY RESS: {name} died, but no game window of {healer} is open.")
            elif dead_hwnd:
                party_ress_busy.set()
                try:
                    await _resurrect(engine, name, dead_hwnd, healer, healer_hwnd)
                finally:
                    party_ress_busy.clear()
                seen.clear()
            break


def party_ress_loop(stop_event):
    """While PARTY RESS is on: resurrect your characters with the healer."""
    try:
        asyncio.run(_party_ress_async(stop_event))
    finally:
        party_ress_on.clear()


async def _wa_alert_async(stop_event):
    """While the WhatsApp toggle is on: read the calibrated party area and
    message the CP group when a member's slot greys out (dies). Reads the game's
    own picture (works behind the overlay); names come from the CP list order."""
    seen = {}       # name -> checks in a row it looked dead
    episode = set()  # names already alerted while still dead (one alert per death)
    last = {}       # name -> time.monotonic() of the last alert (cooldown vs flicker)
    warned_uncal = False
    while not stop_event.is_set():
        await asyncio.to_thread(stop_event.wait, PARTY_RESS_CHECK_SECONDS)
        if not wa_alerts_on.is_set() or party_ress_busy.is_set():
            seen.clear()
            continue
        if not party_cal.get():
            if not warned_uncal:
                print("WhatsApp: set the party area first (Actions > Set party area).")
                warned_uncal = True
            continue
        hwnd = party_game_hwnd()
        if not hwnd:
            seen.clear()
            continue
        try:
            shot = await asyncio.to_thread(window_picture, hwnd)
        except Exception as e:
            print(f"WhatsApp: couldn't read the game: {e}")
            continue
        if shot is None:
            continue
        pw, ph, pbgra = shot
        members = _party_deaths_in_picture(pbgra, pw, ph)
        if members is None:
            continue
        own_hp = _own_hp_in_picture(pbgra, pw, ph)
        # CP list: the members shown in the party window are all names but the
        # last; the last name is YOU (your status is top-left, not in the column).
        cp = [n for n in cp_names.get() if n]
        column = cp[:-1]
        self_name = cp[-1] if cp else None
        dead = set()
        for i, m in enumerate(members):
            if m["dead"]:
                dead.add(column[i] if i < len(column) else f"party position {i + 1}")
        if own_hp is not None and own_hp <= 0.01 and self_name:
            dead.add(self_name)
        seen = {n: seen.get(n, 0) + 1 for n in dead}
        cooldown = float(wa_alerts_settings.get().get("cooldown_seconds", 60) or 0)
        now = time.monotonic()
        for name, count in seen.items():
            if count >= PARTY_RESS_DEAD_READINGS and name not in episode \
                    and now - last.get(name, -1e9) >= cooldown:
                episode.add(name)
                last[name] = now
                print(f"WhatsApp: {name} died - alerting the CP group.")
                notify_whatsapp(f"💀 {name} died!")
        episode &= set(dead)  # someone revived: let a later death alert again


def wa_alert_loop(stop_event):
    """While the WhatsApp toggle is on: message the CP group when a member dies."""
    try:
        asyncio.run(_wa_alert_async(stop_event))
    finally:
        wa_alerts_on.clear()


VK_LCONTROL = 0xA2
retaliate_on = threading.Event()  # set while RETALIATE is turned on
retaliate_window = LatestValue()  # the window RETALIATE watches
_RETALIATE_SAMPLES = [
    ((i % 9) * 4 - 16, (i // 9) * 4 - 16, tuple(int(rgb[k:k + 2], 16) for k in (0, 2, 4)))
    for i, rgb in enumerate(re.findall(".{6}", RETALIATE_ICON_TEMPLATE))]


def retaliate():
    """RETALIATE overlay button: start or stop watching for the attack icon."""
    if retaliate_on.is_set():
        retaliate_on.clear()
        print("RETALIATE: off.")
    else:
        retaliate_window.set(game_hwnd())
        retaliate_on.set()
        print("RETALIATE: on - watching for the attack icon.")


def _is_glow_pink(r, g, b):
    """The attack icon's pink glow: strong red, green and blue about equal."""
    return r >= 170 and r - g >= 35 and abs(g - b) <= 22 and g >= 90


def find_attack_icon(bgra=None, width=None, hwnd=None):
    """Centre (x, y) on screen of the pink attack icon, or None.
    hwnd: the game to look in (default: the one RETALIATE watches)."""
    gx, gy, gw, gh = game_client_rect(hwnd or retaliate_window.get())
    top, bottom = RETALIATE_MARGINS
    rx, ry, w, h = gx, gy + top, gw, max(1, gh - top - bottom)
    if bgra is None:
        _, _, bgra = capture_region(rx, ry, w, h)
        width, ox, oy = w, 0, 0
    else:
        ox, oy = rx, ry  # a full-screen picture: read the region out of it

    def pixel(x, y):
        i = ((oy + y) * width + ox + x) * 4
        return bgra[i + 2], bgra[i + 1], bgra[i]

    found = _match_attack_icon(pixel, w, h)
    return None if found is None else (rx + found[0], ry + found[1])


def attack_icon_in_picture(bgra, width, height):
    """Centre (x, y) of the attack icon in a picture of a game window
    (window_picture: client area only, top row first), or None - so a game
    behind other windows can be checked too."""
    top, bottom = RETALIATE_MARGINS
    h = max(1, height - top - bottom)
    # The same search done with numpy, all at once - a few ms instead of tens
    # (a live scene always has some pinkish effects to check).
    try:
        import numpy as np
        a = np.frombuffer(bgra, np.uint8, count=width * height * 4).reshape(height, width, 4)
        found = _match_attack_icon_np(a[top:top + h, :, 2::-1], width, h)  # a view, no copy
        return None if found is None else (found[0], top + found[1])
    except ImportError:
        pass  # no numpy: the plain search below

    def pixel(x, y):
        i = ((top + y) * width + x) * 4
        return bgra[i + 2], bgra[i + 1], bgra[i]

    found = _match_attack_icon(pixel, width, h)
    return None if found is None else (found[0], top + found[1])


_ATTACK_NP = None  # (sx, sy, ref) arrays of _RETALIATE_SAMPLES, made on first use


def _match_attack_icon_np(rgb, w, h):
    """_match_attack_icon with numpy, on an (h, w, 3) r,g,b array of the search
    area (uint8 or int16; only the pixels actually looked at are converted):
    the same glow grid, cells, centres and template comparison, so the same
    answer - (x, y) in the area, or None."""
    import numpy as np
    global _ATTACK_NP
    if _ATTACK_NP is None:
        _ATTACK_NP = (np.array([s[0] for s in _RETALIATE_SAMPLES]),
                      np.array([s[1] for s in _RETALIATE_SAMPLES]),
                      np.array([s[2] for s in _RETALIATE_SAMPLES], dtype=np.int16))
    sx, sy, ref = _ATTACK_NP
    grid = rgb[0:h:4, 0:w:4].astype(np.int16)
    r, g, b = grid[..., 0], grid[..., 1], grid[..., 2]
    ys, xs = np.nonzero((r >= 170) & (r - g >= 35) & (np.abs(g - b) <= 22) & (g >= 90))
    if len(xs) < 6:
        return None
    hx, hy = xs * 4, ys * 4
    cells = {}
    for key in zip((hx // 48).tolist(), (hy // 48).tolist()):
        cells[key] = cells.get(key, 0) + 1
    centres = set()
    for (cx, cy), count in cells.items():
        if count < 4:
            continue
        mx, my = cx * 48 + 24, cy * 48 + 24
        ring = (np.abs(hx - mx) <= 48) & (np.abs(hy - my) <= 48)
        n = int(ring.sum())
        centres.add((int(hx[ring].sum()) // n // 4 * 4, int(hy[ring].sum()) // n // 4 * 4))
    offs = np.arange(-10, 11, 2)
    dy, dx = np.meshgrid(offs, offs, indexing="ij")  # dy outer, dx inner: same tie order
    best = None
    for cx, cy in centres:
        x0, y0 = cx + dx.ravel(), cy + dy.ravel()
        ok = (x0 >= 16) & (x0 < w - 16) & (y0 >= 16) & (y0 < h - 16)
        if not ok.any():
            continue
        x0, y0 = x0[ok], y0[ok]
        vals = rgb[y0[:, None] + sy[None, :], x0[:, None] + sx[None, :]].astype(np.int16)  # (n, samples, 3)
        score = np.abs(vals - ref[None]).sum(axis=(1, 2)) / (3 * len(sx))
        i = int(np.argmin(score))
        if best is None or score[i] < best[0]:
            best = (float(score[i]), int(x0[i]), int(y0[i]))
    if best is None or best[0] > RETALIATE_MATCH:
        return None
    return best[1], best[2]


def _match_attack_icon(pixel, w, h):
    """Where the pink attack icon is in a w x h area read through pixel(x, y)
    -> (r, g, b): (x, y) in that area, or None. 1) find patches of its pink
    glow (4-pixel grid), 2) at each patch, compare the picture inside with the
    saved one, a few pixels around, keep the best."""
    hits = [(x, y) for y in range(0, h, 4) for x in range(0, w, 4) if _is_glow_pink(*pixel(x, y))]
    if len(hits) < 6:
        return None
    cells = {}
    for x, y in hits:
        cells.setdefault((x // 48, y // 48), []).append((x, y))
    centres = set()
    for (cx, cy), pts in cells.items():
        if len(pts) < 4:
            continue
        mx, my = cx * 48 + 24, cy * 48 + 24
        ring = [(x, y) for x, y in hits if abs(x - mx) <= 48 and abs(y - my) <= 48]
        centres.add((sum(x for x, _ in ring) // len(ring) // 4 * 4,
                     sum(y for _, y in ring) // len(ring) // 4 * 4))
    best = None
    for cx, cy in centres:
        for dy in range(-10, 11, 2):
            for dx in range(-10, 11, 2):
                x0, y0 = cx + dx, cy + dy
                if not (16 <= x0 < w - 16 and 16 <= y0 < h - 16):
                    continue
                diff = sum(abs(a - b) for sx, sy, ref in _RETALIATE_SAMPLES
                           for a, b in zip(pixel(x0 + sx, y0 + sy), ref))
                score = diff / (3 * len(_RETALIATE_SAMPLES))
                if best is None or score < best[0]:
                    best = (score, x0, y0)
    if best is None or best[0] > RETALIATE_MATCH:
        return None
    return best[1], best[2]


def retaliate_loop(stop_event):
    """While RETALIATE is on and the game is in front: when the attack icon
    shows up, click it RETALIATE_CLICKS times, hold left Ctrl and turn SPAM
    on; once the icon has been gone RETALIATE_ICON_GONE_SECONDS, let go of
    Ctrl and turn SPAM off, then keep watching."""
    fighting = False
    last_seen = 0.0

    def stop_fighting(reason):
        nonlocal fighting
        send_inputs([key_event(VK_LCONTROL, up=True)])
        spam_on.clear()
        fighting = False
        print(f"RETALIATE: {reason} - let go of Ctrl, SPAM off.")

    try:
        while not stop_event.is_set():
            in_game = user32.GetForegroundWindow() == retaliate_window.get()
            if not retaliate_on.is_set() or not in_game:
                if fighting:
                    stop_fighting("turned off" if not retaliate_on.is_set()
                                  else "game not in front")
                stop_event.wait(0.2)
                continue
            icon = find_attack_icon()
            now = time.monotonic()
            if icon:
                last_seen = now
                if not fighting:
                    print(f"RETALIATE: attack icon at {icon} - clicking it, Ctrl + SPAM on.")
                    for _ in range(RETALIATE_CLICKS):
                        click(*icon)
                        time.sleep(RETALIATE_CLICK_GAP)
                    send_inputs([key_event(VK_LCONTROL)])
                    spam_window.set(user32.GetForegroundWindow())
                    spam_on.set()
                    fighting = True
            elif fighting and now - last_seen >= RETALIATE_ICON_GONE_SECONDS:
                stop_fighting("attack icon gone")
            stop_event.wait(RETALIATE_CHECK_SECONDS)
    finally:
        send_inputs([key_event(VK_LCONTROL, up=True)])
        if fighting:
            spam_on.clear()
        retaliate_on.clear()


MOUSEEVENTF_RIGHTDOWN, MOUSEEVENTF_RIGHTUP = 0x0008, 0x0010
roam_on = threading.Event()  # set while AUTO-ROAM is turned on
roam_window = LatestValue()  # the window AUTO-ROAM moves in


def auto_roam():
    """AUTO-ROAM overlay button: start or stop wandering around here."""
    if roam_on.is_set():
        roam_on.clear()
        print("AUTO-ROAM: off.")
    else:
        autowalk_on.clear()  # both walk with the same key
        clicker_state.pause()  # random clicks would walk us elsewhere
        roam_window.set(game_hwnd())
        roam_on.set()
        print(f"AUTO-ROAM: on - wandering within {ROAM_RADIUS_SECONDS:g} s of walking "
              "of this spot. Press AUTO-ROAM again to stop.")


geowalk_on = threading.Event()  # set while AUTO WALK or PATROL is turned on
geowalk_window = LatestValue()  # the game AUTO WALK walks in
geowalk_mode = LatestValue()  # "explore" (AUTO WALK), "patrol" (PATROL) or "path" (WALK PATH)
geowalk_path = LatestValue()  # the recorded path's (x, y, z) points, while WALK PATH is on
geowalk_path_name = LatestValue()  # its name (for messages / the Paths window)
geowalk_zone_radius = LatestValue()  # world-unit radius, while HUNT ZONE is on
geowalk_status = LatestValue()  # the walker's latest note (shown as a live status line)
zone_radius_value = LatestValue()  # last radius typed in the Hunt Zone window
zone_radius_value.set(800.0)
geowalk_zone_center = LatestValue()  # (x, y) the running hunt zone is centred on, else None
ai_center = LatestValue()  # (x, y) the gemma3 brain points AI HUNT at (a saved spot or where you stand)
AI_DECIDE_SECONDS = 30  # how often the AI HUNT brain re-decides where to hunt

# Skill rotation: a gemma3-written skill book (skills.json) the helper casts on
# cooldown while a target is up. gemma3 "learns" the class's skills; the helper
# presses them fast (rule-based), which gemma3 is too slow to do itself.
SKILLBOOK_PATH = os.path.join(SCRIPT_DIR, "skills.json")
rotation_on = threading.Event()  # set while "use skills while hunting" is on
skillbook = LatestValue()        # [{key, name, kind, cooldown, mp_frac, needs_target, priority}]
skillbook_class = LatestValue()  # the class the book was made for


def load_skillbook():
    try:
        with open(SKILLBOOK_PATH, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            skillbook_class.set(data.get("class", ""))
            return data.get("skills") or []
        if isinstance(data, list):
            return data
    except (OSError, ValueError):
        pass
    return []


skillbook.set(load_skillbook())


def save_skillbook(class_name, skills):
    skillbook.set(list(skills))
    skillbook_class.set(class_name)
    with open(SKILLBOOK_PATH, "w", encoding="utf-8") as f:
        json.dump({"class": class_name, "skills": skills}, f, indent=1)


# --- World Trading Post sniper: watch the WTP and auto-buy items in range ------
# A slow foreground loop (like the shop scanner): bring the game to the front,
# search the open World Trading Post for each watched item, read the listings by
# OCR, and buy a match whose price is within [min, max] - re-checking the item
# name and price on the confirm dialog before clicking OK. Gold Coin prices.
WTP_CFG_PATH = os.path.join(SCRIPT_DIR, "wtp_targets.json")
WTP_BUYS_PATH = os.path.join(SCRIPT_DIR, "wtp_buys.csv")
WTP_SLOTS = 5                        # items you can watch at once
WTP_DEFAULT_INTERVAL = 12.0          # seconds between sweeps

wtp_on = threading.Event()           # set while the sniper is running
wtp_window_open = threading.Event()  # set while you're typing in the WTP window
wtp_status = LatestValue()           # one-line status for the window
wtp_cfg = LatestValue()              # {"targets":[...], "interval":.., "cap":..}
wtp_spent = LatestValue()            # Gold Coins spent this run
_wtp_counts = {}                     # item name (lower) -> bought this run
_wtp_counts_lock = threading.Lock()
_wtp_log = []                        # recent activity lines for the window list
_wtp_log_lock = threading.Lock()


def _blank_wtp_targets():
    return [{"category": "", "name": "", "min": 0, "max": 0, "max_qty": 1} for _ in range(WTP_SLOTS)]


def load_wtp_cfg():
    cfg = {"targets": _blank_wtp_targets(), "interval": WTP_DEFAULT_INTERVAL, "cap": 0, "scout": False}
    try:
        with open(WTP_CFG_PATH, encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            targets = []
            for t in (data.get("targets") or [])[:WTP_SLOTS]:
                targets.append({
                    "category": str(t.get("category", "") or "").strip(),
                    "name": str(t.get("name", "")).strip(),
                    "min": int(t.get("min", 0) or 0),
                    "max": int(t.get("max", 0) or 0),
                    "max_qty": max(1, int(t.get("max_qty", 1) or 1)),
                })
            while len(targets) < WTP_SLOTS:
                targets.append({"category": "", "name": "", "min": 0, "max": 0, "max_qty": 1})
            cfg["targets"] = targets
            cfg["interval"] = float(data.get("interval", WTP_DEFAULT_INTERVAL) or WTP_DEFAULT_INTERVAL)
            cfg["cap"] = int(data.get("cap", 0) or 0)
            cfg["scout"] = bool(data.get("scout", False))
    except (OSError, ValueError, TypeError):
        pass
    return cfg


wtp_cfg.set(load_wtp_cfg())


def save_wtp_cfg(targets, interval, cap, scout=False):
    cfg = {"targets": targets, "interval": interval, "cap": cap, "scout": scout}
    wtp_cfg.set(cfg)
    try:
        with open(WTP_CFG_PATH, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=1)
    except OSError as e:
        print(f"WTP: could not save {WTP_CFG_PATH}: {e}")


def wtp_targets_list():
    return (wtp_cfg.get() or {}).get("targets") or []


def _wtp_scout_on():
    return bool((wtp_cfg.get() or {}).get("scout"))


def _wtp_interval():
    return max(4.0, float((wtp_cfg.get() or {}).get("interval") or WTP_DEFAULT_INTERVAL))


def _wtp_cap():
    return int((wtp_cfg.get() or {}).get("cap") or 0)


def _wtp_record(line):
    with _wtp_log_lock:
        _wtp_log.append(f"{time.strftime('%H:%M:%S')}  {line}")
        del _wtp_log[:-200]
    print(f"WTP: {line}")


def wtp_log_lines():
    with _wtp_log_lock:
        return list(_wtp_log)


def _wtp_reset_run():
    wtp_spent.set(0)
    with _wtp_counts_lock:
        _wtp_counts.clear()


def _wtp_bought(name):
    with _wtp_counts_lock:
        return _wtp_counts.get(name.lower(), 0)


def _wtp_add_bought(name, price):
    with _wtp_counts_lock:
        _wtp_counts[name.lower()] = _wtp_counts.get(name.lower(), 0) + 1
    wtp_spent.set((wtp_spent.get() or 0) + price)


def _wtp_write_buy(name, price):
    new = not os.path.exists(WTP_BUYS_PATH)
    try:
        with open(WTP_BUYS_PATH, "a", encoding="utf-8", newline="") as f:
            if new:
                f.write("time,item,price_gold_coin\n")
            f.write(f'{time.strftime("%Y-%m-%d %H:%M:%S")},"{name.replace(chr(34), chr(39))}",{price}\n')
    except OSError as e:
        print(f"WTP: could not write {WTP_BUYS_PATH}: {e}")


def skill_rotation_loop(stop):
    """While 'use skills' is on and a target is up, press the character's skills
    from skills.json on their cooldowns (rule-based, fast). Attack/debuff skills
    only fire with a target; buffs/heals fire on their own cooldown. Pressing a
    skill that's still cooling down or out of MP is a harmless no-op in game."""
    last = {}
    while not stop.is_set():
        if not rotation_on.wait(0.3):
            continue
        skills = skillbook.get() or []
        game = game_hwnd()
        if not skills or game not in game_windows():
            time.sleep(0.3)
            continue
        reader = _game_reader()
        try:
            has_target = bool(reader and reader.has_target())
        except Exception:
            has_target = False
        now = time.monotonic()
        for s in skills:
            key = (s.get("key") or "").lower()
            kind = (s.get("kind") or "attack").lower()
            if kind in ("attack", "debuff") and not has_target:
                continue
            if now - last.get(key, 0.0) < max(float(s.get("cooldown", 0) or 0), 1.0):
                continue
            vk = spam_key_vk(key)
            if not vk:
                continue
            if overlay_input_open() or _typing_lock.locked():
                break  # don't fight the helper's own typing / an open edit box
            post_keys([(game, vk)])
            last[key] = now
            time.sleep(0.15)  # stagger casts
        time.sleep(0.25)


def toggle_skill_rotation():
    """'Use skills while hunting' on/off."""
    if rotation_on.is_set():
        rotation_on.clear()
        print("SKILLS: off.")
    else:
        if not (skillbook.get() or []):
            print("SKILLS: no skills.json yet - press 'Learn skills (gemma3)' first.")
            return
        rotation_on.set()
        print(f"SKILLS: on - casting {len(skillbook.get())} skills on cooldown while a target is up.")


def learn_skills(class_name, keys, done=None):
    """Ask gemma3 for a rotation for `class_name` on `keys` and save it to
    skills.json. Runs the model call on its own thread; `done(skills)` is called
    with the result (or [] on failure) for the UI to refresh."""
    def work():
        l2_brain = None
        try:
            sys.path.insert(0, os.path.join(SCRIPT_DIR, "tools"))
            import l2_brain
            l2_brain.ensure_ready()  # Ollama isn't started with the helper any more
            skills = l2_brain.generate_skillbook(class_name, keys)
        except Exception as e:
            print(f"SKILLS: couldn't reach the model ({e}).")
            skills = []
        finally:
            if l2_brain is not None:
                l2_brain.unload_model()  # a one-off job: free the ~8 GB straight away
        if skills:
            save_skillbook(class_name, skills)
            print(f"SKILLS: learned {len(skills)} skills for {class_name} -> skills.json")
            for s in skills:
                print(f"  {s['key']:3} {s['name']:22} {s['kind']:7} cd={s['cooldown']:.0f}s")
        else:
            print("SKILLS: the model returned nothing usable; is Ollama up with gemma3?")
        if done is not None:
            try:
                done(skills)
            except Exception:
                pass

    threading.Thread(target=work, name="learn-skills", daemon=True).start()
# The Hunt Zone window's live top-down map: a loop fills it while the window is
# open, the window draws the zone circle over it.
ZONE_MAP_INTERVAL = 0.25
zone_map_open = LatestValue()   # True while the Hunt Zone window is open
zone_map_data = LatestValue()   # {"char":(x,y), "center":(x,y)|None, "actors":[(x,y,kind)]}
wanted_types = set()  # NPC template ids the hunt zone goes for (empty = any); shared with the walker
# FOLLOW: hunt within a radius of another character that moves around. The zone
# centre tracks this character's live memory position (shared with the walker).
follow_anchor = LatestValue()       # creature id of the character to hunt near, or None
follow_anchor_name = LatestValue()  # its name, for the window and messages
follow_map_open = LatestValue()     # True while the Follow window is open (shares the zone map loop)
follow_players = LatestValue()      # [(distance, name, cid)] nearby, built in the background map loop
#                                     (never read from memory in the Tk thread - that froze the helper)
# Keys (action-bar slots you configure in game) to select the nearest target
# and to attack it, when the walker gets right next to a wanted monster. Stored
# as typed ("1", "q", "F1"); turned into virtual-key codes when the walk starts.
hunt_target_key = LatestValue()
hunt_attack_key = LatestValue()
hunt_range = LatestValue()  # how close (world units) before it attacks a wanted monster
HUNT_RANGE_DEFAULT = 100.0
HUNT_KEYS_PATH = os.path.join(SCRIPT_DIR, "hunt_keys.json")


def _load_hunt_keys():
    try:
        with open(HUNT_KEYS_PATH, encoding="utf-8") as f:
            d = json.load(f)
        hunt_target_key.set(str(d.get("target", "")))
        hunt_attack_key.set(str(d.get("attack", "")))
        hunt_range.set(float(d.get("range", HUNT_RANGE_DEFAULT)))
    except Exception:
        hunt_target_key.set("")
        hunt_attack_key.set("")
        hunt_range.set(HUNT_RANGE_DEFAULT)


def _save_hunt_keys():
    try:
        with open(HUNT_KEYS_PATH, "w", encoding="utf-8") as f:
            json.dump({"target": hunt_target_key.get() or "",
                       "attack": hunt_attack_key.get() or "",
                       "range": hunt_range.get() or HUNT_RANGE_DEFAULT}, f)
    except Exception as e:
        print(f"PATHS: couldn't save the hunt keys: {e}")


_load_hunt_keys()
recording_path = threading.Event()  # set while RECORD PATH is recording a trail
wasd_steer = threading.Event()  # steer recorded-path walks with the keyboard only (no mouse turns)
pause_for_fights = threading.Event()  # pause a walk while Auto Hunt fights a monster, then carry on
pause_for_fights.set()  # on by default - farming loops want to finish each kill before moving on
geowalk_mode.set("explore")
GEOWALK_FOLDER = os.path.join(CAPTURE_DIR, "geonav")
WALK_SPOTS_PATH = os.path.join(SCRIPT_DIR, "walk_spots.json")
WALK_SPOT_SLOTS = 4
# While walking: how often to read HP (status window) and look for the attack
# icon - a player attacking or the character dead stops the walk.
GEOWALK_VITALS_SECONDS = 1.0


def load_walk_spots():
    """The saved spots PATROL walks between: WALK_SPOT_SLOTS entries, each
    {"x", "y", "z", "name"} or None."""
    try:
        with open(WALK_SPOTS_PATH, encoding="utf-8") as f:
            spots = json.load(f)
    except (OSError, ValueError):
        spots = []
    spots = [s if isinstance(s, dict) and "x" in s and "y" in s else None for s in spots]
    return (spots + [None] * WALK_SPOT_SLOTS)[:WALK_SPOT_SLOTS]


walk_spots = LatestValue()
walk_spots.set(load_walk_spots())


def save_walk_spots(spots):
    walk_spots.set(list(spots))
    with open(WALK_SPOTS_PATH, "w", encoding="utf-8") as f:
        json.dump(spots, f, indent=1)


def _start_geowalk(mode, text):
    roam_on.clear()
    autowalk_on.clear()  # they all walk with the same keys
    clicker_state.pause()
    geowalk_window.set(game_hwnd())
    geowalk_mode.set(mode)
    geowalk_on.set()
    print(text)


def auto_walk():
    """AUTO WALK overlay button: explore here by the geodata (tools\\l2_geonav),
    pausing while the game's Auto Hunt fights (a target is selected)."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        print("AUTO WALK: off.")
    else:
        _start_geowalk("explore", "AUTO WALK: on - reading /loc, loading the map, exploring."
                                  " Press AUTO WALK again to stop.")


def patrol():
    """PATROL overlay button: walk between the saved spots (SPOTS window),
    round and round, pausing while Auto Hunt fights."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        print("PATROL: off.")
        return
    spots = [s for s in walk_spots.get() if s]
    if len(spots) < 2:
        print("PATROL: save at least 2 spots first (SPOTS window, 'Save here').")
        return
    _start_geowalk("patrol", f"PATROL: on - walking between {len(spots)} saved spots, round and "
                             "round. Press PATROL again to stop.")


def walk_path(name):
    """Walk a recorded path by name (l2_geonav.load_path), round and round,
    following the memory reader. Stops a walk already on."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        print("WALK PATH: off.")
        return
    try:
        pts = _import_geonav().load_path(name)
    except ImportError as e:
        print(f"WALK PATH: can't start - {e}")
        return
    if not pts or len(pts) < 2:
        print(f"WALK PATH: '{name}' has no points - record it first.")
        return
    geowalk_path.set(pts)
    geowalk_path_name.set(name)
    _start_geowalk("path", f"WALK PATH: on - walking '{name}' ({len(pts)} breadcrumbs), round and "
                           "round. Press it again to stop.")


def add_wanted_type():
    """HUNT ZONE 'Add target': remember the TYPE of the monster you have
    selected, so the zone goes for any of that kind."""
    game = game_hwnd()
    if game not in game_windows():
        print("HUNT ZONE: click into the game first.")
        return
    try:
        import l2_reader
        rd = l2_reader.Reader(_window_pid(game))
        rd.open()
        rd.setup()
    except Exception as e:
        print(f"HUNT ZONE: can't read memory ({e}) - run as administrator.")
        return
    try:
        t = rd.target_type()
    finally:
        rd.close()
    if t is None:
        print("HUNT ZONE: select a monster in the game first, then Add target.")
        return
    wanted_types.add(t)
    print(f"HUNT ZONE: added monster type {t}. Going for {len(wanted_types)}: {sorted(wanted_types)}.")


def clear_wanted_types():
    wanted_types.clear()
    print("HUNT ZONE: wanted list cleared - will roam to any monster.")


def make_spots_trail(name="spots trail"):
    """Generate a walkable trail over the geodata through the saved spots (in
    order) and save it as a path, so it can be walked with WASD from Paths."""
    spots = [s for s in walk_spots.get() if s]
    if len(spots) < 2:
        print("TRAIL: save at least 2 spots first (SPOTS window).")
        return

    def work():
        try:
            geonav = _import_geonav()
            pts = geonav.trail_between([(s["x"], s["y"], s.get("z")) for s in spots],
                                       note=lambda t: print(f"TRAIL: {t}"))
            if not pts:
                print("TRAIL: couldn't build a geodata trail between the spots.")
                return
            geonav.save_path(name, pts)
            print(f"TRAIL: saved '{name}' ({len(pts)} breadcrumbs) - open Paths and Walk it.")
        except Exception as e:
            print(f"TRAIL: failed - {e}")

    threading.Thread(target=work, daemon=True).start()


def hunt_zone(radius):
    """HUNT ZONE: roam only within `radius` world units of where you stand now
    (Auto Hunt fights whatever you pull). Toggles a walk already on off."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        geowalk_zone_center.set(None)
        print("HUNT ZONE: off.")
        return
    try:
        radius = float(radius)
    except (TypeError, ValueError):
        print("HUNT ZONE: type a radius in world units first (e.g. 800).")
        return
    if radius < 100:
        print("HUNT ZONE: radius too small - use at least 100.")
        return
    game = game_hwnd()
    if game not in game_windows():
        print("HUNT ZONE: click into the game first.")
        return
    zone_radius_value.set(radius)
    geowalk_zone_radius.set(radius)
    _start_geowalk("zone", f"HUNT ZONE: on - roaming within {radius:.0f} units of where you stand. "
                           "Press it again to stop.")


def ai_decision_loop(game, radius):
    """While AI HUNT is on: every AI_DECIDE_SECONDS, ask the local gemma3 brain
    (tools/l2_brain.py) where to hunt and point ai_center at it - a saved spot,
    or where the character stands. Its own thread; reads memory off the Tk
    thread. Any failure just keeps hunting where it is."""
    try:
        sys.path.insert(0, os.path.join(SCRIPT_DIR, "tools"))
        import l2_brain
    except Exception as e:
        print(f"AI HUNT: strategy brain unavailable ({e}); it will just hunt where you are.")
        return
    try:
        # Ollama isn't started with the helper any more: start it (and wait
        # for it) and load gemma3 now, so the first decision is fast.
        l2_brain.ensure_ready()
        _ai_decide(l2_brain, radius)
    finally:
        l2_brain.unload_model()  # free its memory as soon as AI Hunt stops
        print("AI HUNT: gemma3 unloaded.")


def _ai_decide(l2_brain, radius):
    """AI HUNT's decision loop (see ai_decision_loop)."""
    last_warm = time.monotonic()
    while geowalk_on.is_set() and geowalk_mode.get() == "aihunt":
        reader = _game_reader()
        pos = None
        if reader is not None:
            try:
                loc = reader.location()
                pos = (float(loc[0]), float(loc[1])) if loc else None
            except Exception:
                pos = None
        if pos is not None:
            try:
                nearby = len(reader.nearby(origin=pos, radius=radius))
            except Exception:
                nearby = 0
            spots = [s for s in (walk_spots.get() or []) if s and s.get("name") and "x" in s and "y" in s]
            by_name = {s["name"]: s for s in spots}
            current, best = None, None
            for s in spots:
                d = ((pos[0] - s["x"]) ** 2 + (pos[1] - s["y"]) ** 2) ** 0.5
                if best is None or d < best:
                    best, current = d, s["name"]
            if best is not None and best > radius + 400:
                current = None  # not actually at any saved spot
            state = {"nearby_monsters": nearby, "spots": list(by_name), "current_spot": current, "place": None}
            try:
                action, spot, reason = l2_brain.decide_hunt(state)
            except Exception as e:
                action, spot, reason = "HUNT_HERE", "", f"brain error ({type(e).__name__})"
            if action == "GO_SPOT" and spot in by_name:
                s = by_name[spot]
                ai_center.set((float(s["x"]), float(s["y"])))
                print(f"AI HUNT: -> {spot} ({reason})")
            else:
                ai_center.set(pos)
                print(f"AI HUNT: hunting here ({reason})")
        # Wait for the next decision; re-warm the model every couple of minutes.
        for _ in range(int(AI_DECIDE_SECONDS * 2)):
            if not (geowalk_on.is_set() and geowalk_mode.get() == "aihunt"):
                return
            if time.monotonic() - last_warm > 120:
                l2_brain.warm_model()
                last_warm = time.monotonic()
            time.sleep(0.5)


def hunt_ai(radius):
    """AI HUNT: gemma3 decides where to hunt (keep hunting here, or move to one
    of your saved spots when an area empties out); the geodata walker and Auto
    Hunt do the moving and fighting. Toggles a walk already on off."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        geowalk_zone_center.set(None)
        ai_center.set(None)
        print("AI HUNT: off.")
        return
    try:
        radius = float(radius)
    except (TypeError, ValueError):
        print("AI HUNT: type a radius in world units first (e.g. 800).")
        return
    if radius < 100:
        print("AI HUNT: radius too small - use at least 100.")
        return
    game = game_hwnd()
    if game not in game_windows():
        print("AI HUNT: click into the game first.")
        return
    zone_radius_value.set(radius)
    geowalk_zone_radius.set(radius)
    ai_center.set(None)
    _start_geowalk("aihunt", f"AI HUNT: on - gemma3 decides where to hunt within {radius:.0f} units, "
                             "moving to your saved spots when an area is empty. Press again to stop.")
    threading.Thread(target=ai_decision_loop, args=(game, radius), name="ai-hunt", daemon=True).start()


def nearby_players():
    """[(distance, name, cid)] for other player characters around you, nearest
    first, names resolved from memory. [] if no reader / none in range."""
    reader = _game_reader()
    if reader is None:
        return []
    out = []
    try:
        for dist, info in reader.players_near():
            cid = info.get("cid")
            if cid in (None, -1, 0):
                continue
            name = reader.name_for_cid(cid) or f"cid {cid & 0xFFFFFFFF}"
            out.append((dist, name, cid & 0xFFFFFFFF))
    except Exception:
        return []
    return out


def hunt_follow(radius):
    """FOLLOW: hunt within `radius` world units of the chosen character, the
    zone sliding along as they move. Toggles a walk already on off."""
    if geowalk_on.is_set():
        geowalk_on.clear()
        geowalk_zone_center.set(None)
        print("FOLLOW: off.")
        return
    cid = follow_anchor.get()
    if not cid:
        print("FOLLOW: pick a character to hunt near first.")
        return
    try:
        radius = float(radius)
    except (TypeError, ValueError):
        print("FOLLOW: type a radius in world units first (e.g. 800).")
        return
    if radius < 100:
        print("FOLLOW: radius too small - use at least 100.")
        return
    game = game_hwnd()
    if game not in game_windows():
        print("FOLLOW: click into the game first.")
        return
    zone_radius_value.set(radius)
    geowalk_zone_radius.set(radius)
    who = follow_anchor_name.get() or f"cid {cid}"
    _start_geowalk("follow", f"FOLLOW: on - hunting within {radius:.0f} units of {who}. "
                             "Press it again to stop.")


def record_path_toggle(name=""):
    """RECORD PATH: start sampling the character's position as you walk (a
    breadcrumb trail), or stop and save it under `name` (auto-named if blank)."""
    if recording_path.is_set():
        recording_path.clear()  # the recording thread sees this, saves and clears up
        print("RECORD PATH: stopping...")
        return
    if geowalk_on.is_set():
        print("RECORD PATH: stop Auto Walk / Patrol / Walk Path first.")
        return
    game = game_hwnd()
    if game not in game_windows():
        print("RECORD PATH: click into the game first, then Record.")
        return
    recording_path.set()
    threading.Thread(target=_record_path_worker, args=(game, name), daemon=True).start()


def _record_path_worker(game, name):
    try:
        l2_geonav = _import_geonav()
    except ImportError as e:
        print(f"RECORD PATH: can't start - {e}")
        recording_path.clear()
        return
    stop = threading.Event()

    def watch():  # the button (turning recording off) ends it
        while recording_path.is_set():
            time.sleep(0.2)
        stop.set()

    threading.Thread(target=watch, daemon=True).start()
    print("RECORD PATH: on - walk the route; press Record again to finish.")
    try:
        pts = l2_geonav.record_path(game, stop, note=lambda t: print(f"RECORD PATH: {t}"))
    except Exception as e:
        print(f"RECORD PATH: failed - {e}")
        pts = []
    finally:
        recording_path.clear()
    if len(pts) >= 2:
        name = (name or "").strip() or time.strftime("path %H-%M-%S")
        try:
            l2_geonav.save_path(name, pts)
            print(f"RECORD PATH: saved '{name}' ({len(pts)} breadcrumbs).")
        except OSError as e:
            print(f"RECORD PATH: couldn't save - {e}")
    else:
        print("RECORD PATH: too short - nothing saved (walk a bit before stopping).")


def geowalk_loop(stop_event):
    """Runs AUTO WALK's walker (tools\\l2_geonav.GeoWalker) while it's on."""
    while not stop_event.is_set():
        if not geowalk_on.wait(0.5):
            continue
        game = geowalk_window.get()
        try:
            l2_geonav = _import_geonav()  # the latest walker, without restarting
        except ImportError as e:
            print(f"AUTO WALK: can't start - {e} (needs numpy, opencv-python and Pillow).")
            geowalk_on.clear()
            continue
        quit_walk = threading.Event()

        def watch():  # the button (or quitting) ends the walk
            while geowalk_on.is_set() and not stop_event.is_set():
                time.sleep(0.2)
            quit_walk.set()

        threading.Thread(target=watch, daemon=True).start()
        patrolling = geowalk_mode.get() == "patrol"
        path_mode = geowalk_mode.get() == "path"
        zone_mode = geowalk_mode.get() == "zone"
        follow_mode = geowalk_mode.get() == "follow"
        aihunt_mode = geowalk_mode.get() == "aihunt"
        # AUTOPILOT: like AI Hunt (a zone around a centre it is told), but the
        # centre is the saved farm spot and the autopilot does the vitals.
        autopilot_mode = geowalk_mode.get() == "autopilot"
        label = ("WALK PATH" if path_mode else "PATROL" if patrolling
                 else "FOLLOW" if follow_mode else "AI HUNT" if aihunt_mode
                 else "AUTOPILOT" if autopilot_mode
                 else "HUNT ZONE" if zone_mode else "AUTO WALK")
        vitals = LatestValue()

        def note(text, label=label):  # print, and publish as the live status line
            geowalk_status.set(text)
            print(f"{label}: {text}")

        geowalk_status.set("starting…")

        def read_vitals():  # HP and the attack icon, about once a second
            while not quit_walk.wait(GEOWALK_VITALS_SECONDS):
                if user32.GetForegroundWindow() != game:
                    continue
                try:
                    vitals.set({"hp": read_bar(game, 1), "t": time.monotonic(),
                                "attacked": find_attack_icon(hwnd=game) is not None})
                except Exception as e:
                    print(f"{label}: couldn't read HP / the attack icon: {e}")

        threading.Thread(target=read_vitals, name="geowalk-vitals", daemon=True).start()
        os.makedirs(GEOWALK_FOLDER, exist_ok=True)
        walker = l2_geonav.GeoWalker(
            game, quit_walk,
            # The helper using the keyboard (not a target: it walks on
            # through Auto Hunt's fights).
            busy=lambda: overlay_input_open() or scan_running.is_set(),
            note=note,
            folder=GEOWALK_FOLDER, typing_lock=_typing_lock,
            stops=[(s["x"], s["y"], s.get("z")) for s in walk_spots.get() if s] if patrolling else None,
            path=geowalk_path.get() if path_mode else None,
            zone_radius=(geowalk_zone_radius.get()
                         if (zone_mode or follow_mode or aihunt_mode or autopilot_mode) else None),
            anchor_cid=follow_anchor.get() if follow_mode else None,
            center_source=(autopilot_center.get if autopilot_mode
                           else ai_center.get if aihunt_mode else None),
            wanted_types=wanted_types,
            wasd=(zone_mode or follow_mode or aihunt_mode or autopilot_mode or patrolling
                  or (path_mode and wasd_steer.is_set())),  # zone/follow/ai/autopilot/patrol always WASD
            fight_pause=pause_for_fights.is_set(), fighting=lambda: bool(current_target.get()),
            loop=patrolling or path_mode,
            # The autopilot reads HP / attackers itself (from a background
            # picture) and decides what to do - the walker just walks.
            vitals=(lambda: None) if autopilot_mode else vitals.get,
            record=not path_mode, see=not path_mode,
            target_key=spam_key_vk(hunt_target_key.get() or ""),
            attack_key=spam_key_vk(hunt_attack_key.get() or ""),
            attack_range=hunt_range.get(),
            show_tip=lambda xy: minimap_dot.set((xy[0], xy[1], time.monotonic())))
        walker.run()
        geowalk_on.clear()
        geowalk_status.set("")


# ---------------------------------------------------------------------------
# AUTOPILOT: keep one character farming by itself, in the background.
# The game's own Auto Hunt does the fighting and the geodata walker
# ("autopilot" walk mode) keeps it inside a radius of a saved spot. This
# supervisor handles what Auto Hunt can't: dying (wait for a resurrection -
# e.g. from your healer with PARTY RESS - accept it and start Auto Hunt again;
# optionally To Village + the My Teleport key after N minutes), leaving when a
# watched player comes near or a player attacks, and nudging Auto Hunt when
# nothing has been fought for a while. It reads that game's memory plus one
# picture of its window every couple of seconds - no OCR or AI in the normal
# loop - and only posts keys/clicks to the game's window, so it never takes
# your mouse or focus. One game at a time (it drives the walker). Keep that
# game's window open (it may be behind others, but not minimized).

AUTOPILOT_CFG_PATH = os.path.join(SCRIPT_DIR, "autopilot.json")
AUTOPILOT_TICK = 2.0            # seconds between checks
AUTOPILOT_DEAD_READINGS = 2     # HP empty this many checks in a row = dead
AUTOPILOT_LAND_WAIT = 60.0      # seconds a teleport / respawn may take to land
AUTOPILOT_ARRIVED = 4000.0      # within this many units of the spot = there
AUTOPILOT_ESCAPED = 3000.0      # moved this far by the escape key = it worked
AUTOPILOT_HUNT_PROBE = 8.0      # seconds to see if Auto Hunt is already fighting
AUTOPILOT_NUDGE_CHECK = 60.0    # after nudging Auto Hunt: seconds to see it fight
AUTOPILOT_RESS_LOOK = 3.0       # while dead: seconds between looks for a ress offer
autopilot_on = threading.Event()        # set while the autopilot runs
autopilot_window = LatestValue()        # the game window it drives
autopilot_center = LatestValue()        # (x, y): the walker's zone centre
autopilot_status = LatestValue()        # one short status line
autopilot_log = collections.deque(maxlen=40)  # recent events, for its window

AUTOPILOT_DEFAULTS = {
    "spot": None,               # {"x", "y", "z"}: where to farm
    "radius": 1200,             # world units the walker keeps to around the spot
    "hunt_key": "z",            # the game's Auto Hunt on/off key
    "return_key": "",           # a My Teleport shortcut that takes you to the spot
    "escape_key": "",           # a shortcut that takes you to safety (Scroll of Escape...)
    "village_minutes": 0,       # dead this long with no ress: To Village (0 = never, wait)
    "stuck_minutes": 6,         # nothing fought this long: press the Auto Hunt key
    "escape_minutes": 10,       # after escaping: rest this long before going back
    "escape_on_watched": True,  # leave when a watched (Radar) player comes near
    "escape_on_attack": True,   # leave when a player attacks (the attack icon)
}


def load_autopilot_cfg():
    cfg = dict(AUTOPILOT_DEFAULTS)
    try:
        with open(AUTOPILOT_CFG_PATH, encoding="utf-8") as f:
            saved = json.load(f)
        if isinstance(saved, dict):
            cfg.update({k: v for k, v in saved.items() if k in AUTOPILOT_DEFAULTS})
    except (OSError, ValueError):
        pass
    return cfg


def save_autopilot_cfg(cfg):
    with open(AUTOPILOT_CFG_PATH, "w", encoding="utf-8") as f:
        json.dump({k: cfg.get(k, v) for k, v in AUTOPILOT_DEFAULTS.items()}, f, indent=1)


def _autopilot_owns(hwnd):
    """True while the autopilot drives this game - it handles that game's
    resurrections itself, so A. RESS / PARTY RESS leave its OK and Z alone."""
    return autopilot_on.is_set() and hwnd == autopilot_window.get()


def _ap_note(text):
    """An autopilot event: the status line, its window's log and the helper log."""
    autopilot_status.set(text)
    autopilot_log.append(f"{time.strftime('%H:%M:%S')} {text}")
    print(f"AUTOPILOT: {text}")


def _ap_dist(pos, center):
    return ((pos[0] - center[0]) ** 2 + (pos[1] - center[1]) ** 2) ** 0.5


def _ap_position(reader):
    """(x, y, z) of the character from memory, or None."""
    try:
        loc = reader.location()
        return (float(loc[0]), float(loc[1]), float(loc[2])) if loc else None
    except Exception:
        return None


def _ap_picture_vitals(hwnd):
    """(own HP 0..1 or None, a player attacking?) from one picture of the game
    window, asked of Windows - so it works with the game behind other windows.
    (None, False) when there's no picture (minimized) or no status window."""
    try:
        shot = window_picture(hwnd)
    except Exception:
        shot = None
    if shot is None:
        return None, False
    w, h, bgra = shot
    try:
        hp = _ap_own_hp(bgra, w, h)
    except Exception:
        hp = None
    try:
        attacked = attack_icon_in_picture(bgra, w, h) is not None
    except Exception:
        attacked = False
    return hp, attacked


_ap_status_at = None    # (width, height, lx, ly): where the status window was found
_ap_status_found = 0.0  # time.monotonic() of that search


def _ap_own_hp(bgra, w, h):
    """Own HP like _own_hp_in_picture, but remembering where the status window
    is, so most checks read just the bar (the full search is ~40 ms, the bar
    well under 1 ms). Searches again every minute, when the picture size
    changes, and before trusting an empty bar - so a moved window can't fake
    a death."""
    global _ap_status_at, _ap_status_found
    now = time.monotonic()

    def search():
        global _ap_status_at, _ap_status_found
        found = find_status_labels(w, h, bgra)
        _ap_status_found = now
        _ap_status_at = (w, h, *found[0]) if found else None

    if _ap_status_at is None or _ap_status_at[:2] != (w, h) or now - _ap_status_found > 60:
        search()
    if _ap_status_at is None:
        return None
    hp = _hp_bar_at(bgra, w, h, *_ap_status_at[2:])
    if hp is not None and hp <= 0.01 and _ap_status_found != now:
        search()  # empty: confirm with a fresh search before believing it
        if _ap_status_at is None:
            return None
        hp = _hp_bar_at(bgra, w, h, *_ap_status_at[2:])
    return hp


def _ap_watched_near(reader):
    """Name of a watched (Radar) player within the warn distance, or None."""
    if not watched_players:
        return None
    try:
        radius = watch_warn_dist.get() or WATCH_WARN_DEFAULT
        for _d, info in reader.players_near(radius=radius):
            name = watched_players.get(str(info.get("cid")))
            if name:
                return name
    except Exception:
        pass
    return None


def _ap_has_target(reader):
    try:
        return bool(reader.has_target())
    except Exception:
        return False


def _ap_press(hwnd, vk):
    """Tap a key in the game's window (posted - no focus or mouse needed)."""
    if vk is not None:
        post_keys([(hwnd, vk)])


def _ap_walk(hwnd, center, radius):
    """Start the geodata walker in AUTOPILOT mode on this game (or re-point it):
    it roams within `radius` of `center`, pausing while Auto Hunt fights."""
    autopilot_center.set((float(center[0]), float(center[1])))
    if geowalk_on.is_set() and geowalk_mode.get() == "autopilot" and geowalk_window.get() == hwnd:
        return
    if geowalk_on.is_set():  # another walk is on: let it finish handing over
        geowalk_on.clear()
        time.sleep(1.0)
    roam_on.clear()
    autowalk_on.clear()  # they all walk with the same keys
    clicker_state.pause()
    geowalk_zone_radius.set(float(radius))
    geowalk_window.set(hwnd)
    geowalk_mode.set("autopilot")
    geowalk_on.set()


def _ap_stop_walk():
    if geowalk_on.is_set() and geowalk_mode.get() == "autopilot":
        geowalk_on.clear()


_ap_ocr = None


def _ap_click_village(hwnd):
    """Dead: find the death window's "To Village" button in a picture of the
    game (OCR, only now - not in the normal loop) and click it there. True if
    clicked. If it isn't found, the text on screen goes to the log, so the
    keyword can be tuned to what the client really shows."""
    global _ap_ocr
    shot = window_picture(hwnd)
    if shot is None:
        return False
    w, h, bgra = shot
    try:
        if _ap_ocr is None:
            _ap_ocr = create_ocr_engine()
        lines = asyncio.run(ocr_boxes(_ap_ocr, w, h, bgra))
    except Exception as e:
        print(f"AUTOPILOT: couldn't read the death window ({e}).")
        return False
    hit = next((ln for ln in lines if "village" in compact(ln[0])), None)
    if hit is None:
        print("AUTOPILOT: no 'village' button seen. Text on screen: "
              + " | ".join(ln[0] for ln in lines[:40]))
        return False
    _, x0, y0, x1, y1 = hit
    post_click(hwnd, (x0 + x1) // 2, (y0 + y1) // 2)
    return True


def _ap_ress_offer(hwnd):
    """Where the OK of a resurrection offer is in the game's picture (the same
    background check A. RESS uses: OCR of just the dialog area), or None."""
    global _ap_ocr
    try:
        if _ap_ocr is None:
            _ap_ocr = create_ocr_engine()
        return asyncio.run(_background_ress_ok(_ap_ocr, hwnd))
    except Exception as e:
        print(f"AUTOPILOT: couldn't look for a resurrection offer ({e}).")
        return None


def _ap_start_hunting(hwnd, reader, hunt_vk, center, radius, alive):
    """Walk the zone and make sure Auto Hunt is on. Its key toggles, so first
    give it a few seconds: if a target comes up, it's already hunting."""
    _ap_walk(hwnd, center, radius)
    end = time.monotonic() + AUTOPILOT_HUNT_PROBE
    while alive() and time.monotonic() < end:
        if _ap_has_target(reader):
            return "was already on"
        time.sleep(0.5)
    _ap_press(hwnd, hunt_vk)
    return "switched on"


def _ap_wait_until(cond, seconds, alive):
    end = time.monotonic() + seconds
    while alive() and time.monotonic() < end:
        if cond():
            return True
        time.sleep(1.0)
    return False


def autopilot_loop(stop_event):
    """Runs the AUTOPILOT supervisor while it's on (see the notes above)."""
    while not stop_event.is_set():
        if not autopilot_on.wait(1.0):
            continue
        try:
            reason = _autopilot_run(stop_event)
        except Exception as e:
            reason = f"stopped by an error ({type(e).__name__}: {e})"
        _ap_stop_walk()
        autopilot_on.clear()
        _ap_note(f"off - {reason}")


def _autopilot_run(stop_event):
    """The supervisor's state machine. Returns why it stopped."""
    hwnd = autopilot_window.get()
    cfg = load_autopilot_cfg()
    spot = cfg.get("spot")
    if not spot:
        return "no farm spot saved (stand there and press Save spot)"
    if hwnd not in game_windows():
        return "the game window is gone"
    reader = _mem_reader_for(_window_pid(hwnd))
    if reader is None:
        return "can't read the game's memory (run the helper as administrator)"
    hunt_vk = spam_key_vk(str(cfg.get("hunt_key") or ""))
    return_vk = spam_key_vk(str(cfg.get("return_key") or ""))
    escape_vk = spam_key_vk(str(cfg.get("escape_key") or ""))
    if hunt_vk is None:
        return "set the Auto Hunt key (e.g. z)"
    center = (float(spot["x"]), float(spot["y"]))
    radius = max(200.0, float(cfg.get("radius") or 1200))
    stuck_secs = max(60.0, float(cfg.get("stuck_minutes") or 6) * 60)

    def alive():
        return autopilot_on.is_set() and not stop_event.is_set() and hwnd in game_windows()

    def nap(seconds):
        end = time.monotonic() + seconds
        while alive() and time.monotonic() < end:
            time.sleep(0.25)

    def at_spot():
        p = _ap_position(reader)
        return p is not None and _ap_dist(p, center) <= AUTOPILOT_ARRIVED

    state, empty, kills, tries = "start", 0, 0, 0
    last_fight = time.monotonic()
    last_corpse = None
    nudged_at = 0.0
    last_warn = 0.0
    died_at = town_at = rest_until = ress_look = 0.0
    _ap_note(f"on - farming within {radius:.0f} of ({center[0]:.0f}, {center[1]:.0f})")
    while alive():
        pos = _ap_position(reader)
        hp, attacked = _ap_picture_vitals(hwnd)
        if hp is not None:  # an unreadable bar (loading, a menu over it) changes nothing
            empty = empty + 1 if hp <= 0.01 else 0
        now = time.monotonic()

        if state == "start":  # get to the spot, then hunt
            if pos is not None and _ap_dist(pos, center) > AUTOPILOT_ARRIVED:
                state = "return"
                continue
            how = _ap_start_hunting(hwnd, reader, hunt_vk, center, radius, alive)
            _ap_note(f"hunting (Auto Hunt {how})")
            state, last_fight, nudged_at = "hunt", time.monotonic(), 0.0
            continue

        if state == "hunt":
            if empty >= AUTOPILOT_DEAD_READINGS:
                _ap_stop_walk()
                died_at, ress_look, tries = now, 0.0, 0
                _ap_note(f"died ({kills} kills this run) - waiting for a resurrection")
                state = "dead"
                continue
            danger = None
            if cfg.get("escape_on_watched"):
                who = _ap_watched_near(reader)
                if who:
                    danger = f"{who} (watched) is near"
            if not danger and cfg.get("escape_on_attack") and attacked:
                danger = "a player is attacking"
            if danger:
                if escape_vk is not None:
                    _ap_stop_walk()
                    _ap_note(f"{danger} - escaping")
                    state, tries = "escape", 0
                    continue
                if now - last_warn > 30:
                    last_warn = now
                    _ap_note(f"{danger} - no Escape key set, staying")
            if not geowalk_on.is_set():  # the walker was stopped: put it back
                _ap_walk(hwnd, center, radius)
            fighting = _ap_has_target(reader)
            if fighting:
                last_fight = now
                if nudged_at:
                    nudged_at = 0.0
                    _ap_note("Auto Hunt is fighting again")
            try:  # a kill = the target at 0 HP; each corpse counted once
                t = reader.target()
                if t and t != last_corpse and reader.target_dead():
                    kills, last_corpse = kills + 1, t
            except Exception:
                pass
            if nudged_at and now - nudged_at > AUTOPILOT_NUDGE_CHECK:
                # The nudge didn't bring a fight: it was on and there's simply
                # nothing here - press again so it's left on, and walk on.
                _ap_press(hwnd, hunt_vk)
                nudged_at, last_fight = 0.0, now
                _ap_note("nothing to fight nearby - Auto Hunt left on, walking on")
            elif not nudged_at and now - last_fight > stuck_secs:
                _ap_press(hwnd, hunt_vk)
                nudged_at = now
                _ap_note(f"nothing fought for {stuck_secs / 60:.0f} min - pressed the Auto Hunt key")
            hp_text = "?" if hp is None else f"{hp * 100:.0f}%"
            autopilot_status.set(f"hunting - {kills} kills - HP {hp_text}")
            nap(AUTOPILOT_TICK)
            continue

        if state == "dead":
            if hp is not None and hp > 0.05:
                _ap_note("resurrected - starting Auto Hunt again")
                state = "start"  # Auto Hunt is off after a death: start presses its key
                continue
            if now - ress_look >= AUTOPILOT_RESS_LOOK:
                ress_look = now
                ok = _ap_ress_offer(hwnd)
                if ok:
                    post_click(hwnd, *ok)
                    _ap_note("resurrection offered - pressed OK")
                    nap(3.0)  # let it stand up before reading the HP again
                    continue
            village = float(cfg.get("village_minutes") or 0)
            if village > 0 and now - died_at >= village * 60:  # optional fallback
                if _ap_click_village(hwnd):
                    _ap_note(f"no resurrection in {village:.0f} min - pressed To Village")
                    town_at, tries = time.monotonic(), 0
                    state = "town"
                    continue
                tries += 1
                if tries >= 3:
                    return "dead, and couldn't find the To Village button (its text is in the log)"
            autopilot_status.set(f"dead - waiting for a resurrection ({(now - died_at) / 60:.0f} min)")
            nap(AUTOPILOT_TICK)
            continue

        if state == "town":  # respawning in town
            if hp is not None and hp > 0.05 and now - town_at > 10:
                state, tries = "return", 0
                continue
            if now - town_at > 120:
                return "didn't come back to life in town"
            autopilot_status.set("respawning in town...")
            nap(AUTOPILOT_TICK)
            continue

        if state == "return":  # back to the spot with the My Teleport key
            if pos is not None and _ap_dist(pos, center) <= AUTOPILOT_ARRIVED:
                state = "start"
                continue
            if return_vk is None:
                return "away from the spot and no My Teleport key set"
            tries += 1
            if tries > 3:
                return "the My Teleport key didn't bring me back to the spot"
            _ap_note("teleporting back to the spot (My Teleport key)")
            _ap_press(hwnd, return_vk)
            if _ap_wait_until(at_spot, AUTOPILOT_LAND_WAIT, alive):
                tries = 0
                nap(5.0)  # let the area load before walking
                state = "start"
            continue

        if state == "escape":
            before = pos
            if _ap_has_target(reader):  # Auto Hunt fighting would cancel the cast
                _ap_press(hwnd, hunt_vk)
                time.sleep(0.5)
            _ap_press(hwnd, escape_vk)

            def gone():
                p = _ap_position(reader)
                return p is not None and before is not None and _ap_dist(p, before) > AUTOPILOT_ESCAPED

            if not _ap_wait_until(gone, AUTOPILOT_LAND_WAIT, alive):
                tries += 1
                if tries >= 2:
                    return "the escape key didn't take me away"
                continue
            minutes = float(cfg.get("escape_minutes") or 10)
            _ap_note(f"escaped - resting {minutes:.0f} min before going back")
            rest_until, tries = time.monotonic() + minutes * 60, 0
            state = "rest"
            continue

        if state == "rest":
            if now >= rest_until:
                state = "return"
                continue
            autopilot_status.set(f"resting - back in {(rest_until - now) / 60:.0f} min")
            nap(AUTOPILOT_TICK)
            continue
    return "helper closing" if stop_event.is_set() else (
        "turned off" if not autopilot_on.is_set() else "the game window is gone")


def _roam_can_move():
    """AUTO-ROAM moves only while it's on, you have no target, the game is in
    front, and nothing else (typing, invites, a scan) is using the keyboard."""
    return (roam_on.is_set() and not current_target.get() and not overlay_input_open()
            and not _typing_lock.locked() and not scan_running.is_set()
            and user32.GetForegroundWindow() == roam_window.get())


def _turn_camera(degrees):
    """Turn the camera by holding the right button and dragging sideways
    (positive = to the right). Returns the degrees actually turned."""
    pixels = int(round(degrees / ROAM_DEG_PER_PIXEL))
    move_mouse(*ROAM_TURN_POINT)
    time.sleep(0.05)
    send_inputs([mouse_input(MOUSEEVENTF_RIGHTDOWN)])
    moved = 0
    try:
        time.sleep(0.05)
        while moved != pixels:
            d = max(-20, min(20, pixels - moved))
            send_inputs([mouse_input(MOUSEEVENTF_MOVE, d, 0)])  # relative move
            moved += d
            time.sleep(0.01)
    finally:
        send_inputs([mouse_input(MOUSEEVENTF_RIGHTUP)])
    time.sleep(0.2)
    return moved * ROAM_DEG_PER_PIXEL


VIEW_REGION = (420, 90, 1240, 720)  # x, y, w, h: game world, clear of most panels
VIEW_SCALE = 10  # compare the view shrunk 10x (averages out small moving things)
VIEW_MAX_SHIFT = 12  # largest shift searched, in shrunk pixels (= 120 screen px)


def view_gray(bgra=None, width=None):
    """The game view (VIEW_REGION) shrunk VIEW_SCALE times, as grey bytes."""
    x0, y0, w, h = VIEW_REGION
    if bgra is None:
        _, _, bgra = capture_region(x0, y0, w, h)
        width, x0, y0 = w, 0, 0
    s = VIEW_SCALE
    out = bytearray()
    for by in range(h // s):
        for bx in range(w // s):
            total = 0
            for yy in range(y0 + by * s, y0 + by * s + s, 3):
                i = (yy * width + x0 + bx * s) * 4
                for xx in range(0, s * 4, 12):
                    total += bgra[i + xx] + bgra[i + xx + 1] + bgra[i + xx + 2]
            out.append(total // (3 * ((s + 2) // 3) ** 2))
    return bytes(out)


def match_views(start, now, max_shift=VIEW_MAX_SHIFT):
    """How far the scene in `now` is shifted from `start` (same camera
    direction): returns (sx, sy, difference) in shrunk pixels; sx > 0 = the
    scene moved right, sy > 0 = it moved down. Lower difference = closer.
    In testing: same spot ~0.1-1.3, after walking away 16-27."""
    w, h = VIEW_REGION[2] // VIEW_SCALE, VIEW_REGION[3] // VIEW_SCALE
    m = max_shift
    best = None
    for sy in range(-m, m + 1):
        for sx in range(-m, m + 1):
            total = count = 0
            for y in range(max(0, sy), min(h, h + sy), 2):
                row_s = (y - sy) * w - sx
                row_n = y * w
                for x in range(max(0, sx), min(w, w + sx), 2):
                    total += abs(start[row_s + x] - now[row_n + x])
                    count += 1
            score = total / count
            if best is None or score < best[2]:
                best = (sx, sy, score)
    return best


def _plan_roam_step(x, y, heading):
    """Pick (new heading, walk seconds) that keeps the walk inside the circle.
    Prefers gentle turns; if nothing fits, heads back toward the start."""
    for spread in (60, 120, 180):
        for _ in range(15):
            h = (heading + random.uniform(-spread, spread)) % 360
            t = random.uniform(*ROAM_STEP_SECONDS)
            nx = x + t * math.sin(math.radians(h))
            ny = y + t * math.cos(math.radians(h))
            if math.hypot(nx, ny) <= ROAM_RADIUS_SECONDS:
                return h, t
    home = math.degrees(math.atan2(-x, -y)) % 360
    return home, max(0.5, min(ROAM_STEP_SECONDS[1], math.hypot(x, y)))


class _RoamStopped(Exception):
    pass


class _Roam:
    """One AUTO-ROAM session. Position (x = right, y = ahead of the starting
    camera direction, in seconds of walking) is tracked by adding up camera
    turns and walking time; the view screenshot from the start confirms when
    it's really back in the middle."""

    def __init__(self, vk):
        self.vk = vk
        self.x = self.y = 0.0
        self.heading = 0.0  # camera direction; 0 = the direction at the start
        self.take_start_screenshot()

    def take_start_screenshot(self):
        self.start_view = view_gray()
        try:
            with open(ROAM_START_SCREENSHOT, "wb") as f:
                f.write(encode_png(*capture_screen()))
        except OSError as e:
            print(f"AUTO-ROAM: could not save {ROAM_START_SCREENSHOT}: {e}")
        self.x = self.y = 0.0

    def check(self):
        """Stop if AUTO-ROAM was turned off (only its button does that).
        Wait - without moving - while you have a target, the game isn't in
        front, etc., and carry on afterwards."""
        if not roam_on.is_set():
            raise _RoamStopped("turned off")
        target = current_target.get()
        if target:
            print(f"AUTO-ROAM: paused - target: {target}")
        while not _roam_can_move():
            if not roam_on.is_set():
                raise _RoamStopped("turned off")
            time.sleep(0.1)
        if target:
            print("AUTO-ROAM: no target any more - roaming again")

    def face(self, heading):
        self.check()
        turn = ((heading - self.heading + 180) % 360) - 180
        if abs(turn) >= 1:
            self.heading = (self.heading + _turn_camera(turn)) % 360
        return turn

    def walk(self, seconds):
        """Hold W for `seconds` (pausing if the game isn't in front)."""
        walked = 0.0
        while walked < seconds - 0.01:
            self.check()
            send_inputs([key_event(self.vk)])
            start = time.monotonic()
            try:
                while time.monotonic() - start < seconds - walked and _roam_can_move():
                    time.sleep(0.05)
            finally:
                send_inputs([key_event(self.vk, up=True)])
            walked += time.monotonic() - start
        self.x += walked * math.sin(math.radians(self.heading))
        self.y += walked * math.cos(math.radians(self.heading))
        return walked

    def view_difference(self):
        """Face the starting direction and compare the view with the start."""
        self.face(0.0)
        time.sleep(0.3)
        return match_views(self.start_view, view_gray(), max_shift=3)[2]

    def roam_step(self):
        heading, seconds = _plan_roam_step(self.x, self.y, self.heading)
        turn = self.face(heading)
        walked = self.walk(seconds)
        print(f"AUTO-ROAM: turned {turn:+.0f} deg, walked {walked:.1f} s -> "
              f"{math.hypot(self.x, self.y):.1f} s from the middle")

    def return_to_middle(self):
        """Walk back by the counted turns and time, then make sure with the
        start screenshot; search with short steps if the view doesn't match."""
        dist = math.hypot(self.x, self.y)
        if dist > 0.2:
            self.face(math.degrees(math.atan2(-self.x, -self.y)) % 360)
            self.walk(dist)
        best = self.view_difference()
        print(f"AUTO-ROAM: back in the middle? view difference {best:.1f} "
              f"(match is {ROAM_VIEW_MATCH:g} or less)")
        step = ROAM_PROBE_SECONDS
        for _ in range(ROAM_PROBE_ROUNDS):
            if best <= ROAM_VIEW_MATCH:
                break
            improved = False
            for direction in (0, 90, 180, 270):
                self.face(direction)
                self.walk(step)
                diff = self.view_difference()
                if diff < best:
                    print(f"AUTO-ROAM: closer - stepping {direction} deg: {diff:.1f}")
                    best, improved = diff, True
                    break
                self.face((direction + 180) % 360)  # no better: step back
                self.walk(step)
            if not improved:
                step /= 2
        if best <= ROAM_VIEW_MATCH:
            print(f"AUTO-ROAM: in the middle (view difference {best:.1f}).")
        else:
            print(f"AUTO-ROAM: couldn't match the start view (best {best:.1f}) - "
                  "the crowd may have changed. Using this spot as the new middle.")
            self.face(0.0)
            self.take_start_screenshot()
        self.x = self.y = 0.0


def roam_loop(stop_event):
    """While AUTO-ROAM is on: roam inside a circle of ROAM_RADIUS_SECONDS
    around where it was turned on, returning to the middle (checked with the
    start screenshot) every ROAM_CHECK_EVERY steps or if it ends up outside.
    It pauses while you have a target and carries on when the target is gone;
    only the AUTO-ROAM button turns it off."""
    vk = user32.VkKeyScanW(ord(AUTOWALK_KEY)) & 0xFF
    try:
        while not stop_event.is_set():
            if not roam_on.is_set():
                stop_event.wait(0.1)
                continue
            try:
                roam = _Roam(vk)
                print(f"AUTO-ROAM: start view saved to {ROAM_START_SCREENSHOT}")
                steps = 0
                while not stop_event.is_set():
                    roam.roam_step()
                    steps += 1
                    outside = math.hypot(roam.x, roam.y) > ROAM_RADIUS_SECONDS
                    if outside or steps % ROAM_CHECK_EVERY == 0:
                        roam.return_to_middle()
            except _RoamStopped as e:
                if roam_on.is_set():
                    print(f"AUTO-ROAM: stopped - {e}.")
                roam_on.clear()
    finally:
        send_inputs([key_event(vk, up=True)])
        send_inputs([mouse_input(MOUSEEVENTF_RIGHTUP)])
        roam_on.clear()


def spam_loop(stop_event):
    """While spam_on is set, press keys every interval_ms until stop_event
    is set:
     - in the game Spam was turned on in, the SPAMEDIT keys in order. While
       that game is in front they're typed like a keyboard; while it's in
       the background or minimized they're sent straight to its window (the
       game takes them there too), so you can use other windows meanwhile;
     - in every other game ticked in SPAMEDIT's "Other windows" (in the
       background, minimized or in front), that character's own keys in order.
    Holds off while an invite is being typed, while an overlay window with
    text fields is open and while a shop scan runs."""
    settings, keys, interval = None, [], SPAM_INTERVAL_SECONDS
    index = 0
    others = {}  # minimized game window -> [its keys, next index]
    next_press = time.perf_counter()
    target_ok, next_check = False, 0.0
    while not stop_event.is_set():
        if spam_settings.get() is not settings:  # changed in SPAMEDIT
            settings = spam_settings.get()
            keys = [(vk, [key_event(vk), key_event(vk, up=True)])
                    for vk in map(spam_key_vk, settings["keys"]) if vk is not None]
            interval = settings["interval_ms"] / 1000
            index = 0
            next_check = 0.0
        target = spam_window.get()
        now = time.perf_counter()
        if spam_on.is_set() and now >= next_check:
            # Only ever sent to game windows, never to whatever else.
            next_check = now + 1.0
            games = game_windows()
            target_ok = bool(target) and target in games
            if not target_ok and not _u32.IsWindow(target or 0):
                print("SPAM: its game window closed - off.")
                spam_on.clear()
            # Which other games are ticked, with which keys (in the background,
            # minimized or in front - each gets its own keys).
            wanted = {}
            for hwnd in games:
                entry = settings["windows"].get(character_names.get(hwnd) or "")
                if hwnd != target and entry and entry["on"]:
                    vks, _ = parse_key_list(entry["keys"])
                    if vks:
                        wanted[hwnd] = vks
            others = {h: [vks, others[h][1] if h in others and others[h][0] == vks else 0]
                      for h, vks in wanted.items()}
        if (not spam_on.is_set() or not (target_ok and keys or others) or _typing_lock.locked()
                or overlay_input_open() or scan_running.is_set()):
            time.sleep(0.02)
            next_press = time.perf_counter()
            continue
        posts = []  # (window, key) to send straight to windows in the background
        front = user32.GetForegroundWindow()
        if target_ok and keys:
            vk, events = keys[index % len(keys)]
            index = (index + 1) % len(keys)
            if front == target:
                send_inputs(events)
            else:
                posts.append((target, vk))
        for hwnd, state in others.items():
            vks, i = state
            if hwnd == front:  # you switched to it: type its keys like a keyboard
                send_inputs([key_event(vks[i % len(vks)]), key_event(vks[i % len(vks)], up=True)])
            else:
                posts.append((hwnd, vks[i % len(vks)]))
            state[1] = (i + 1) % len(vks)
        if posts:
            post_keys(posts)
        next_press = max(next_press + interval, time.perf_counter())
        wait_until(next_press)
    spam_on.clear()


def mirror_loop(stop_event):
    """While mirror_on is set: a listed key pressed while the main game is in
    front is pressed once in every ticked game (in the background or
    minimized). Only the listed keys are looked at. Nothing is copied while a
    modifier is held (Alt+F4, Ctrl+1 on another hotbar...), while the helper
    types or presses keys itself, or while an editor window is open."""
    settings, keys = None, []
    was_down = {}  # listed key -> down at the last look; a key not in it isn't a new press
    followers, next_check = {}, 0.0  # game window -> the keys it skips
    while not stop_event.is_set():
        if not mirror_on.is_set():
            was_down, next_check = {}, 0.0
            time.sleep(0.05)
            continue
        if mirror_settings.get() is not settings:  # changed in MIRROREDIT
            settings = mirror_settings.get()
            keys = parse_key_list(settings["keys"])[0]
            was_down, next_check = {}, 0.0
        main = mirror_window.get()
        now = time.perf_counter()
        if now >= next_check:
            next_check = now + 1.0
            if not _u32.IsWindow(main or 0):
                print("MIRROR: its main game closed - off.")
                mirror_on.clear()
                continue
            followers = {hwnd: mirror_skip_keys(hwnd) for hwnd in mirror_followers(main)}
        pressed = []
        for vk in keys:
            # The low bit catches a press so short it was over between two looks.
            state = user32.GetAsyncKeyState(vk)
            if vk in was_down and not was_down[vk] and state & 0x8001:
                pressed.append(vk)
            was_down[vk] = bool(state & 0x8000)
        if (pressed and followers and user32.GetForegroundWindow() == main
                and not _typing_lock.locked() and not overlay_input_open()
                and not scan_running.is_set() and not any(is_down(m) for m in MODIFIER_KEYS)):
            own = spam_keys_in(main)
            presses = [(hwnd, vk) for vk in pressed if vk not in own
                       for hwnd, skip in followers.items() if vk not in skip]
            if presses:
                post_keys(presses)
        time.sleep(MIRROR_LOOK_SECONDS)
    mirror_on.clear()


_post_message = ctypes.WinDLL("user32").PostMessageW
_post_message.argtypes = [wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM]
_post_message.restype = wt.BOOL


def post_keys(presses):
    """Press and release keys in windows that aren't in front (or are
    minimized) by sending them the key messages directly. presses is
    [(window, virtual-key code)]; all go down together, then up."""
    for hwnd, vk in presses:
        _post_message(hwnd, 0x0100, vk, 1 | (scan_code(vk) << 16))  # WM_KEYDOWN
    time.sleep(0.02)  # held a moment, so the game sees it down in at least one frame
    for hwnd, vk in presses:
        _post_message(hwnd, 0x0101, vk, 1 | (scan_code(vk) << 16) | (3 << 30))  # WM_KEYUP


def post_key(hwnd, vk, up=False, repeat=False):
    """Post a single key-down or key-up to a window that isn't in front, so a
    key can be HELD across calls (down now, up later) - what the geodata walker
    needs to drive a background game. repeat=True marks a key-down as an OS
    autorepeat (previous-state bit set), to sustain a long hold."""
    sc = scan_code(vk)
    if up:
        _post_message(hwnd, 0x0101, vk, 1 | (sc << 16) | (3 << 30))  # WM_KEYUP
    else:
        _post_message(hwnd, 0x0100, vk, 1 | (sc << 16) | ((1 << 30) if repeat else 0))  # WM_KEYDOWN


def post_click(hwnd, x, y):
    """Left click at (x, y) of the window's picture without moving the real
    mouse, for a window that isn't in front."""
    point = (y << 16) | x
    _post_message(hwnd, 0x0200, 0, point)  # WM_MOUSEMOVE
    time.sleep(0.05)  # the game has to see the pointer over the button first
    _post_message(hwnd, 0x0201, 1, point)  # WM_LBUTTONDOWN (MK_LBUTTON)
    time.sleep(0.05)
    _post_message(hwnd, 0x0202, 0, point)  # WM_LBUTTONUP


def post_chat_line(hwnd, text):
    """Type a chat line in a window that isn't in front: Enter, the text as
    characters, Enter. If the game ignored the characters, Enter would only
    open and close an empty chat line."""
    post_keys([(hwnd, VK_RETURN)])
    time.sleep(INVITE_CHAT_OPEN_DELAY_SECONDS)
    for char in text:
        _post_message(hwnd, 0x0102, ord(char), 1)  # WM_CHAR
        time.sleep(INVITE_KEY_DELAY_SECONDS)
    time.sleep(0.1)
    post_keys([(hwnd, VK_RETURN)])


def healer_target(hwnd, name, ress_vk=None):
    """The healer's game, in the background: /target name, then the resurrect
    key if given. Holds Spam and Mirror off meanwhile, so no key lands in the
    open chat line. False if the helper was busy typing for too long."""
    if not _typing_lock.acquire(timeout=5):
        return False
    try:
        post_chat_line(hwnd, f"/target {name}")
        if ress_vk is not None:
            time.sleep(0.5)  # the target has to arrive from the server first
            post_keys([(hwnd, ress_vk)])
        return True
    finally:
        _typing_lock.release()


def _closest_name(name, names):
    """The one of names this name is: equal, or nearly (a letter lost when it
    was read). The closest counts: alts' names can differ by one letter only."""
    best = max(names, key=lambda n: difflib_ratio(name, n), default=None)
    return best if best is not None and _same_name(name, best) else None


def healer_window(healer):
    """The healer's game window, or None."""
    windows = {character_names.get(h): h for h in game_windows() if character_names.get(h)}
    return windows.get(_closest_name(healer, list(windows)))


def party_positions(main):
    """The CP list as the party window of the main game shows it: in order,
    without the main character (it isn't in its own party window)."""
    names = [n for n in cp_names.get() if n]
    me = _closest_name(character_names.get(main) or "", names)
    return [n for n in names if n != me]


async def _dead_party_names(engine, main, healer):
    """Who looks dead from the main game: (names, positions no name is known
    for). Position N in the party window is name N of the CP list, unless the
    grey name reads as another name of that list (someone left, a summon)."""
    dead, unknown = set(), []
    me = character_names.get(main) or ""
    hp = read_bar(main, 1)
    if me and hp is not None and hp <= 0.01:
        dead.add(_closest_name(me, [n for n in cp_names.get() if n]) or me)
    members = read_party(main)
    if any(m["hp"] <= 0.01 for m in members):
        names = party_positions(main)
        await _party_names(engine, members, set(names) | {healer})
        for position, m in enumerate(members):
            if m["hp"] <= 0.01:
                if m["name"]:
                    dead.add(m["name"])
                elif position < len(names):
                    dead.add(names[position])
                else:
                    unknown.append(position + 1)
    return dead, unknown


async def _mirror_ress_async(stop_event):
    try:
        engine = create_ocr_engine()
    except ImportError:
        print("MIRROR: resurrecting is disabled: the OCR packages can't be loaded.")
        return
    seen = {}  # name -> checks in a row it looked dead
    tried = {}  # name -> time.monotonic() of the last try
    next_cast, next_warning = 0.0, 0.0
    while not stop_event.is_set():
        await asyncio.to_thread(stop_event.wait, PARTY_RESS_CHECK_SECONDS)
        settings = mirror_settings.get()
        main = mirror_window.get()
        healer = settings["healer"]
        ress_vk = spam_key_vk(settings["ress_key"]) if settings["ress_key"] else None
        # The party window is read off the screen: the main game must be in front.
        if (not mirror_on.is_set() or not healer or ress_vk is None or party_ress_on.is_set()
                or user32.GetForegroundWindow() != main):
            seen.clear()
            continue
        try:
            dead, unknown = await _dead_party_names(engine, main, healer)
        except Exception as e:
            print(f"MIRROR: couldn't read the party: {e}")
            continue
        seen = {n: seen.get(n, 0) + 1 for n in dead}
        tried = {n: t for n, t in tried.items() if n in dead}
        now = time.monotonic()
        healer_hwnd = healer_window(healer)
        # The same character as the CP list spells it, and as its status window read.
        healer_dead = bool({healer, _closest_name(healer, [n for n in cp_names.get() if n])} & set(seen))
        problem = None
        if unknown:
            problem = (f"position {unknown[0]} in the party window died, but the CP list has no name "
                       "for it - fill it in with Edit CP.")
        if healer_dead:
            problem = f"{healer} is dead - nobody to resurrect with."
        elif dead and not healer_hwnd:
            problem = f"someone died, but no game window of {healer} is open."
        if problem and now >= next_warning:
            print(f"MIRROR: {problem}")
            next_warning = now + PARTY_RESS_RETRY_SECONDS
        if not healer_hwnd or healer_dead or now < next_cast:
            continue
        for name, count in seen.items():
            if count < PARTY_RESS_DEAD_READINGS or now - tried.get(name, -1e9) < PARTY_RESS_RETRY_SECONDS:
                continue
            tried[name] = now
            next_cast = now + MIRROR_RESS_GAP_SECONDS
            print(f"MIRROR: {name} died - {healer}: /target {name}, key {settings['ress_key']}.")
            if not await asyncio.to_thread(healer_target, healer_hwnd, name, ress_vk):
                print("MIRROR: the helper was busy typing - trying again soon.")
                tried.pop(name, None)
            break


def mirror_ress_loop(stop_event):
    """While Mirror is on with a healer and a resurrect key set: the healer
    resurrects whoever dies, from the background."""
    asyncio.run(_mirror_ress_async(stop_event))


def wait_until(deadline):
    """Wait until time.perf_counter() reaches deadline. Windows can't sleep
    for less than about 0.5 ms, so the last 2 ms are timed by checking the
    clock in a loop (this keeps one CPU core busy while SPAM runs)."""
    while True:
        remaining = deadline - time.perf_counter()
        if remaining <= 0:
            return
        if remaining > 0.002:
            time.sleep(remaining - 0.002)


# --- SCAN SHOPS: read every Sell private store on screen ----------------------
# Steps per shop: find its "<Private Store - Sell>" header with OCR, hover a
# little under the owner's name and double-click to open the store, hover
# every item and read its tooltip, then close the store with its X.
# The only clicks are that double-click and the X. It never buys.

scan_running = threading.Event()  # set while a scan runs
scan_stop = threading.Event()  # set to ask the scan to stop
scan_status = LatestValue()  # one-line status for the scan window
_scan_results_lock = threading.Lock()
_scan_results = []  # dicts: owner, name, qty, unit, total, verified, match


class ScanAborted(Exception):
    pass


def scan_results():
    with _scan_results_lock:
        return list(_scan_results)


def move_mouse(x, y):
    """Move the mouse to (x, y) without clicking."""
    vx = user32.GetSystemMetrics(SM_XVIRTUALSCREEN)
    vy = user32.GetSystemMetrics(SM_YVIRTUALSCREEN)
    vw = user32.GetSystemMetrics(SM_CXVIRTUALSCREEN)
    vh = user32.GetSystemMetrics(SM_CYVIRTUALSCREEN)
    send_inputs([mouse_input(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE | MOUSEEVENTF_VIRTUALDESK,
                             ((x - vx) * 65535) // (vw - 1), ((y - vy) * 65535) // (vh - 1))])


class _ScanMouse:
    """Moves and clicks for the scan, and notices when you grab the mouse:
    if the pointer isn't where the scan left it, the scan stops."""

    def __init__(self):
        self.expected = None

    def check(self):
        if scan_stop.is_set():
            raise ScanAborted("stopped")
        if self.expected:
            x, y = cursor_pos()
            if abs(x - self.expected[0]) > 25 or abs(y - self.expected[1]) > 25:
                raise ScanAborted("you moved the mouse")

    def _check_point(self, x, y):
        for ox, oy, ow, oh in overlay_rects.get() or []:
            if ox <= x < ox + ow and oy <= y < oy + oh:
                raise ScanAborted("an overlay window is covering the game there - move it aside")

    def move(self, x, y):
        self.check()
        self._check_point(x, y)
        move_mouse(x, y)
        self.expected = (x, y)

    def click(self, x, y):
        self.check()
        self._check_point(x, y)
        click(x, y)
        self.expected = (x, y)

    def double_click(self, x, y):
        self.move(x, y)
        for _ in range(2):
            send_inputs([mouse_input(MOUSEEVENTF_LEFTDOWN)])
            time.sleep(0.03)
            send_inputs([mouse_input(MOUSEEVENTF_LEFTUP)])
            time.sleep(0.08)


async def _read_screen(engine):
    shot = capture_screen()
    return shot, await ocr_boxes(engine, *shot)


def _store_headers(lines):
    """'<Private Store - Sell/Buy>' signs above players (not window titles)."""
    return [ln for ln in lines if "privatestore" in compact(ln[0]) and "(" not in ln[0]]


def _is_sell_header(line):
    return "sel" in line[0].lower() or "ell" in line[0].lower()


def _owner_hover_point(header, lines):
    """A little under the shop owner's name. The name is the first text 18-90
    px below the header (closer lines are the shop's own message). If OCR
    can't read the name (e.g. a targeted name in brackets), use the sign's
    fixed size: 76 px below the header with a message line, 60 px without."""
    _, x0, _, x1, y1 = header
    cx = (x0 + x1) // 2
    near = [ln for ln in lines if ln[1] < cx + 90 and ln[3] > cx - 90]
    names = sorted((ln for ln in near if 18 <= ln[2] - y1 <= 90), key=lambda ln: ln[2])
    if names:
        return (names[0][1] + names[0][3]) // 2, names[0][4] + 20
    has_message = any(0 <= ln[2] - y1 < 18 for ln in near)
    return cx, y1 + (76 if has_message else 60)


def _store_window_title(lines):
    """The open store window's title line, e.g. 'Private Store(Sell) - NAME'."""
    return next((ln for ln in lines if "privatestore(" in ln[0].lower().replace(" ", "")), None)


def _close_button(bgra, width, title):
    """The window's grey X: 225-255 px right of the title's centre (the
    brighter icon left of it toggles the inventory)."""
    _, x0, y0, x1, y1 = title
    xc, yc = (x0 + x1) // 2, (y0 + y1) // 2
    cols = [x for x in range(xc + 225, min(width, xc + 256))
            if max(min(bgra[(y * width + x) * 4:(y * width + x) * 4 + 3])
                   for y in range(yc - 8, yc + 9)) > 80]
    return ((cols[0] + cols[-1]) // 2, yc) if len(cols) >= 6 else None


def _slot_has_item(bgra, width, x0, y0, size=28):
    """Empty slots are near-black; an item icon is bright and colourful."""
    total = bright = 0
    for y in range(y0 + 4, y0 + size, 2):
        for x in range(x0 + 4, x0 + size, 2):
            i = (y * width + x) * 4
            total += 1
            bright += max(bgra[i], bgra[i + 1], bgra[i + 2]) > 70
    return bright / total > 0.25


def name_matches(name, search):
    """Loose match, since OCR can get a letter wrong ('Einhasadls')."""
    a, b = compact(name), compact(search)
    if not a or not b:
        return False
    return b in a or difflib.SequenceMatcher(None, a, b).ratio() >= SCAN_NAME_MATCH


async def _close_store_window(engine, mouse):
    """Close the open store window, if any. Returns True when none is open."""
    (width, _, bgra), lines = await _read_screen(engine)
    title = _store_window_title(lines)
    if not title:
        return True
    point = _close_button(bgra, width, title)
    if not point:
        return False
    mouse.click(*point)
    await asyncio.sleep(0.8)
    _, lines = await _read_screen(engine)
    return _store_window_title(lines) is None


async def _read_item(engine, mouse, cx, cy):
    """Hover an item slot and read its tooltip (enlarged and whitened)."""
    mouse.move(cx, cy)
    await asyncio.sleep(0.7)
    width, height = screen_size()
    x0, y0 = max(0, cx - 40), max(0, cy - 460)
    lines = await ocr_region(engine, x0, y0, min(width, cx + 380) - x0, cy - y0,
                             SCAN_TOOLTIP_SCALE, whiten_text=True)
    return parse_item_tooltip(lines)


def _record(result):
    with _scan_results_lock:
        _scan_results.append(result)
    new_file = not os.path.exists(SCAN_RESULTS_PATH)
    try:
        with open(SCAN_RESULTS_PATH, "a", encoding="utf-8", newline="") as f:
            if new_file:
                f.write("time,owner,item,quantity,unit_price,total_price,verified\n")
            name = result["name"].replace('"', "'")
            f.write(f'{time.strftime("%Y-%m-%d %H:%M:%S")},{result["owner"]},"{name}",'
                    f'{result["qty"]},{result["unit"]},{result["total"]},{result["verified"]}\n')
    except OSError as e:
        print(f"SCAN: could not write {SCAN_RESULTS_PATH}: {e}")


async def _scan_store(engine, mouse, owner, search):
    """Read every item in the open store. Returns True if one matches search."""
    (width, _, bgra), lines = await _read_screen(engine)
    title = _store_window_title(lines)
    labels = sorted((ln for ln in lines if title and "sale" in ln[0].lower()
                     and 0 < ln[2] - title[4] < 60), key=lambda ln: ln[1])
    if not labels:
        print(f"SCAN: {owner}: item list not found in the store window")
        return False
    gx, gy = labels[0][1] + 1, labels[0][4] + 12  # top-left of the first slot
    for row in range(SCAN_SLOT_ROWS):
        for col in range(SCAN_SLOT_COLS):
            x0, y0 = int(gx + col * SCAN_SLOT_PITCH), int(gy + row * SCAN_SLOT_PITCH)
            if not _slot_has_item(bgra, width, x0, y0):
                continue
            item = await _read_item(engine, mouse, x0 + 16, y0 + 16)
            if not item:
                print(f"SCAN: {owner}: could not read the item at slot {row + 1},{col + 1}")
                continue
            item["owner"] = owner
            item["match"] = bool(search) and name_matches(item["name"], search)
            _record(item)
            mark = "✓" if item["verified"] else "~"
            print(f"SCAN: {owner}: {item['name']} x{item['qty']} @ {item['unit']:,} "
                  f"(total {item['total']:,}) {mark}")
            if item["match"]:
                return True
    return False


async def _scan_shops(search):
    try:
        engine = create_ocr_engine()
    except ImportError:
        scan_status.set("OCR is not installed (winrt packages)")
        return
    mouse = _ScanMouse()
    if not await _close_store_window(engine, mouse):
        scan_status.set("A store window is open and couldn't be closed")
        return
    _, lines = await _read_screen(engine)
    sells = [hd for hd in _store_headers(lines) if _is_sell_header(hd)]
    print(f"SCAN: {len(sells)} sell shop(s) on screen" + (f", looking for {search!r}" if search else ""))
    for n, header in enumerate(sells, 1):
        scan_status.set(f"Shop {n}/{len(sells)}: opening…")
        # Players shift a little; find this header again near where it was.
        _, lines = await _read_screen(engine)
        near = [hd for hd in _store_headers(lines)
                if abs(hd[1] - header[1]) < 40 and abs(hd[2] - header[2]) < 40]
        if not near:
            continue
        point = _owner_hover_point(near[0], lines)
        if in_excluded_region(*point):
            print(f"SCAN: shop {n} is behind an interface panel - skipped")
            continue
        mouse.move(*point)
        await asyncio.sleep(0.7)  # let the hover bubble appear
        mouse.double_click(*point)
        title = None
        for _ in range(5):  # the character may walk to the shop first
            await asyncio.sleep(0.8)
            _, lines = await _read_screen(engine)
            title = _store_window_title(lines)
            if title:
                break
        if not title:
            print(f"SCAN: shop {n} did not open - skipped")
            continue
        owner = title[0].split("-", 1)[-1].strip()
        if "sell" not in title[0].lower():
            await _close_store_window(engine, mouse)
            continue
        scan_status.set(f"Shop {n}/{len(sells)}: reading {owner}…")
        if await _scan_store(engine, mouse, owner, search):
            scan_status.set(f"FOUND at {owner} - store left open")
            return
        if not await _close_store_window(engine, mouse):
            scan_status.set(f"Couldn't close {owner}'s store - stopped")
            return
    count = len(scan_results())
    scan_status.set(f"Done: {len(sells)} shop(s), {count} item(s)"
                    + (f" - {search!r} not found" if search else ""))


def _scan_thread(search):
    was_active, _ = clicker_state.snapshot()
    clicker_state.pause()  # random clicks would close store windows
    saved = cursor_pos()
    try:
        asyncio.run(_scan_shops(search))
    except ScanAborted as e:
        scan_status.set(f"Stopped: {e}")
        print(f"SCAN: stopped ({e})")
    except Exception as e:  # keep the overlay alive whatever happens
        scan_status.set(f"Error: {e}")
        traceback.print_exc()
    finally:
        if not (scan_status.get() or "").startswith("FOUND"):
            move_mouse(*saved)
        if was_active:
            clicker_state.toggle()
        scan_running.clear()


def start_scan(search):
    """Scan the Sell shops on screen in a background thread."""
    if scan_running.is_set():
        return
    if _typing_lock.locked():
        scan_status.set("Wait for the invites to finish typing")
        return
    with _scan_results_lock:
        _scan_results.clear()
    scan_stop.clear()
    scan_running.set()
    scan_status.set("Starting…")
    threading.Thread(target=_scan_thread, args=(search,), name="scan-shops", daemon=True).start()


# --- World Trading Post sniper worker ----------------------------------------
class _WtpAbort(Exception):
    pass


_wtp_expected = [None]   # where the sniper last left the pointer (grab detection)


def _wtp_guard():
    if not wtp_on.is_set():
        raise _WtpAbort("switched off")
    if scan_running.is_set():
        raise _WtpAbort("a shop scan is running")
    if _wtp_expected[0]:
        x, y = cursor_pos()
        if abs(x - _wtp_expected[0][0]) > 30 or abs(y - _wtp_expected[0][1]) > 30:
            raise _WtpAbort("you moved the mouse")


def _wtp_click(x, y):
    _wtp_guard()
    click(int(x), int(y))
    _wtp_expected[0] = (int(x), int(y))
    time.sleep(0.12)


def _wtp_move(x, y):
    _wtp_guard()
    move_mouse(int(x), int(y))
    _wtp_expected[0] = (int(x), int(y))


def _cx(box):   # box = (text, x0, y0, x1, y1)
    return (box[1] + box[3]) // 2


def _cy(box):
    return (box[2] + box[4]) // 2


def _wtp_find(lines, needle, exact=False):
    key = compact(needle)
    for ln in lines:
        c = compact(ln[0])
        if (c == key) if exact else (key in c):
            return ln
    return None


def _wtp_dlabel(lines, needle):
    """A label inside the confirm dialog (left column, middle of the screen),
    so we don't match the same word on the listing behind it."""
    key = compact(needle)
    for ln in lines:
        if compact(ln[0]) == key and 740 <= ln[1] <= 900 and 420 <= ln[2] <= 650:
            return ln
    return None


def _wtp_is_open(lines):
    return _wtp_find(lines, "worldtradingpost") is not None or _wtp_find(lines, "tradingpost") is not None


def _wtp_price_of(text):
    m = re.match(r"\s*([\d,]+)", text)
    return int(m.group(1).replace(",", "")) if m else None


def _wtp_int(text):
    digits = re.sub(r"[^\d]", "", text or "")
    return int(digits) if digits else None


# The category tabs in order, left to right, as compact names.
WTP_TAB_ORDER = ["adena", "equip", "artifact", "enchantscroll", "supplies", "misc"]


def _wtp_tab_index(name):
    """Index of a category in the tab row, matching loosely (OCR / trailing dot)."""
    c = compact(name)
    for i, tab in enumerate(WTP_TAB_ORDER):
        if c and (c in tab or tab in c):
            return i
    return None


def _wtp_tab_point(lines, category):
    """Screen (x, y) to click for a category tab. Uses the tab's own label when
    OCR reads it; otherwise interpolates its x from the other tabs that were
    read, since the tabs sit evenly spaced in a fixed order (inactive tabs are
    dim and OCR them unreliably)."""
    want = _wtp_tab_index(category)
    if want is None:
        return None
    known = []  # (index, x_center, y_center) of every tab label we can read
    for ln in lines:
        if 330 <= _cy(ln) <= 382 and ln[1] > 500:
            i = _wtp_tab_index(ln[0])
            if i is not None:
                known.append((i, _cx(ln), _cy(ln)))
    for i, cx, cy in known:
        if i == want:
            return (cx, cy)          # read the wanted tab directly
    if len(known) < 2:
        return None
    # Linear fit x = a*index + b from the readable tabs, then evaluate at `want`.
    n = len(known)
    idxs = [k[0] for k in known]
    xs = [k[1] for k in known]
    mean_i, mean_x = sum(idxs) / n, sum(xs) / n
    denom = sum((i - mean_i) ** 2 for i in idxs)
    if denom == 0:
        return None
    a = sum((idxs[k] - mean_i) * (xs[k] - mean_x) for k in range(n)) / denom
    b = mean_x - a * mean_i
    y = sum(k[2] for k in known) // n
    return (int(round(a * want + b)), int(y))


def _wtp_rows(lines):
    """[{name, total, qty, y}] for the listing rows now on screen, from the
    full-screen OCR. total/qty may be None when the thin digits don't read
    (small numbers like '11' are often dropped); the caller re-reads the cells
    of the rows it cares about, zoomed."""
    total_h = _wtp_find(lines, "totalprice")
    if not total_h:
        return []
    header_y, price_x0 = total_h[4], total_h[1]
    rows = []
    for nm in lines:
        if nm[2] <= header_y or not (470 <= nm[1] <= 790) or len(compact(nm[0])) < 3:
            continue
        ny = _cy(nm)
        total = qty = None
        for ln in lines:
            if abs(_cy(ln) - ny) > 14:
                continue
            if (price_x0 - 60) <= ln[1] <= (price_x0 + 170):
                p = _wtp_price_of(ln[0])
                if p is not None:
                    total = p
            elif 820 <= ln[1] <= 985:
                q = _wtp_int(ln[0])
                if q is not None:
                    qty = q
        rows.append({"name": nm[0].strip(), "total": total, "qty": qty, "y": ny})
    return rows


async def _wtp_total_price(engine, y):
    """Re-read the Total Price cell for the row at y, enlarged and whitened, so
    thin numbers the full-screen OCR dropped (e.g. '11') are read. Gold Coins
    as a whole number, or None."""
    try:
        got = await ocr_region(engine, 1000, y - 15, 135, 30, scale=3, whiten_text=True)
    except Exception:
        return None
    for ln in sorted(got, key=lambda b: b[1]):
        p = _wtp_price_of(ln[0])
        if p is not None:
            return p
    return None


def _wtp_crop_png(shot, lines):
    """PNG of just the listing table (column headers + rows) for the vision
    model, so the small text isn't lost to downscaling of the whole screen."""
    w, h, bgra = shot
    total_h = _wtp_find(lines, "totalprice")
    y0 = max(0, (total_h[2] - 6) if total_h else 414)
    x0, x1 = 485, min(w, 1320)
    y1 = min(h, y0 + 12 * 48)
    cw, ch = x1 - x0, y1 - y0
    stride = cw * 4
    out = bytearray(ch * stride)
    for row in range(ch):
        src = ((y0 + row) * w + x0) * 4
        out[row * stride:(row + 1) * stride] = bgra[src:src + stride]
    return encode_png(cw, ch, bytes(out))


def _wtp_vision_rows(shot, lines):
    """Ask gemma3 (vision) to read the listing table. [] if it can't (model
    not up, timeout), so the caller falls back to zoomed-cell OCR."""
    try:
        png = _wtp_crop_png(shot, lines)
    except Exception:
        return []
    return l2_brain.read_wtp_rows(png)


def _wtp_vis_unit(g):
    """Unit price of a vision row: its own unit, else total / quantity."""
    if g.get("unit") is not None:
        return g["unit"]
    if g.get("total") is not None:
        return g["total"] / max(1, g.get("qty") or 1)
    return None


def _wtp_match(ocr_rows, vis_rows, target, lo, hi):
    """Pair the name-matching rows OCR found (for their on-screen click
    positions) with the vision model's prices, top-to-bottom, and keep the ones
    whose unit price is in [lo, hi]. Cheapest first."""
    vis = [g for g in vis_rows if name_matches(g["name"], target["name"])]
    out = []
    for r, g in zip(ocr_rows, vis):
        unit = _wtp_vis_unit(g)
        if unit is not None and lo <= unit <= hi:
            out.append({"name": r["name"], "y": r["y"], "unit": unit,
                        "total": g.get("total"), "qty": g.get("qty") or 1})
    out.sort(key=lambda c: c["unit"])
    return out


async def _wtp_select_tab(engine, category):
    """Click the category tab (Misc, Equip, …) for the next item, if one is set."""
    if not category:
        return
    _shot, lines = await _read_screen(engine)
    pt = _wtp_tab_point(lines, category)
    if pt:
        _wtp_click(*pt)                 # first click brings the game forward
        time.sleep(0.12)
        _wtp_click(*pt)                 # second click reliably selects the tab
        await asyncio.sleep(0.6)
    else:
        _wtp_record(f"tab {category!r} not found - using the current tab")


async def _wtp_sort_cheapest(engine):
    """Click the Unit Price column header so the cheapest listings sort to the
    top, where they're on screen (the sniper reads only visible rows, so an
    unsorted list hides cheaper listings further down). Flips to ascending if
    the first click sorted high-to-low."""
    for _ in range(2):
        _shot, lines = await _read_screen(engine)
        uh = _wtp_find(lines, "unitprice")
        if not uh:
            return
        _wtp_click(_cx(uh), _cy(uh))
        await asyncio.sleep(0.7)
        _shot, lines = await _read_screen(engine)
        rows = sorted([r for r in _wtp_rows(lines) if r["total"] is not None], key=lambda r: r["y"])
        if len(rows) < 2:
            return
        qt = await _wtp_quantity(engine, rows[0]["y"])
        qb = await _wtp_quantity(engine, rows[-1]["y"])
        if rows[0]["total"] / max(1, qt) <= rows[-1]["total"] / max(1, qb):
            return   # ascending: cheapest on top
        # otherwise it's high-to-low; loop clicks the header again to flip it


async def _wtp_search(engine, name):
    """Type an item name into the Search box and press Search."""
    _shot, lines = await _read_screen(engine)
    btn = _wtp_find(lines, "search", exact=True)
    if not btn:
        raise _WtpAbort("can't find the Search button")
    cy = _cy(btn)
    field_x = btn[1] - 200
    _wtp_click(field_x, cy)           # first click brings the game forward / positions
    time.sleep(0.12)
    _wtp_click(field_x, cy)           # second click reliably focuses the search field
    time.sleep(0.15)
    press_key(0x23)                   # End
    for _ in range(30):
        press_key(0x08)               # Backspace - clear whatever was there
    type_text(name)
    time.sleep(0.1)
    _wtp_click(_cx(btn), cy)          # Search
    await asyncio.sleep(1.0)          # let the results load


async def _wtp_read_value(engine, lines, label_key):
    """Read the number to the right of a dialog label (Total Price / Gold
    Coins), enlarged and whitened. None if it can't be read."""
    label = _wtp_dlabel(lines, label_key)
    if not label:
        return None
    try:
        got = await ocr_region(engine, label[3] + 8, label[2] - 8, 360,
                               (label[4] - label[2]) + 16, scale=2, whiten_text=True)
    except Exception:
        return None
    for ln in got:
        v = _wtp_price_of(ln[0])
        if v is not None:
            return v
    return None


async def _wtp_quantity(engine, y):
    """Read the Quantity cell for the row centred at y (a plain integer),
    enlarged and whitened. The game's Unit Price = Total Price / Quantity, and
    this reads far more reliably than that tiny decimal column. Defaults to 1."""
    try:
        got = await ocr_region(engine, 815, y - 15, 170, 30, scale=3, whiten_text=True)
    except Exception:
        return 1
    for ln in sorted(got, key=lambda b: b[1]):
        n = _wtp_int(ln[0])
        if n and n > 0:
            return n
    return 1


def _wtp_cancel(prompt):
    try:
        _wtp_click(prompt[3] - 42, prompt[4] + 28)
    except _WtpAbort:
        pass


async def _wtp_buy(engine, row, target, cart_x):
    """Click a row's Purchase cart, then confirm only if the dialog still shows
    the right item, the unit price is in range, and there are enough Gold Coins.
    unit price = total / quantity."""
    name, y, qty = row["name"], row["y"], row["qty"]
    _wtp_click(cart_x, y)
    await asyncio.sleep(0.7)
    _shot, lines = await _read_screen(engine)
    prompt = _wtp_find(lines, "continue") or _wtp_find(lines, "purchasetheitems")
    if not prompt:
        _wtp_record(f"{name}: buy dialog didn't open - skipped")
        return
    # The item the dialog is actually about (between "Item Information" and "Total Price").
    info, tot = _wtp_dlabel(lines, "iteminformation"), _wtp_dlabel(lines, "totalprice")
    dlg_name = ""
    if info and tot:
        between = sorted((ln for ln in lines if info[4] < ln[2] < tot[2]
                          and ln[1] > 760 and len(compact(ln[0])) >= 3), key=lambda ln: ln[2])
        if between:
            dlg_name = between[0][0].strip()
    if dlg_name and not name_matches(dlg_name, target["name"]):
        _wtp_cancel(prompt)
        _wtp_record(f"safety: dialog shows {dlg_name!r}, wanted {target['name']!r} - cancelled")
        return
    dlg_total = await _wtp_read_value(engine, lines, "totalprice")
    exp_total = row.get("total")
    # The listing can shift between reading it and clicking: make sure the
    # dialog is for the same price we decided to buy at.
    if dlg_total is not None and exp_total and abs(dlg_total - exp_total) > max(1, 0.05 * exp_total):
        _wtp_cancel(prompt)
        _wtp_record(f"{name}: listing changed (dialog total {dlg_total} vs {exp_total}) - cancelled")
        return
    unit = row.get("unit")
    lo = target.get("min", 0) or 0
    hi = target.get("max", 0) or 0
    hi = hi if hi > 0 else 10 ** 12
    if unit is not None and not (lo <= unit <= hi):
        _wtp_cancel(prompt)
        _wtp_record(f"{name}: unit {unit:.2f} out of range - cancelled")
        return
    total = dlg_total if dlg_total is not None else exp_total
    if total is None:
        _wtp_cancel(prompt)
        _wtp_record(f"{name}: couldn't read the dialog price - cancelled")
        return
    balance = await _wtp_read_value(engine, lines, "goldcoins")
    if balance is not None and balance < total:
        _wtp_cancel(prompt)
        _wtp_record(f"{name}: not enough Gold Coins ({balance}/{total}) - cancelled")
        wtp_status.set(f"Short on Gold Coins ({balance}); still watching")
        return
    _wtp_click(prompt[1] + 36, prompt[4] + 28)   # OK
    await asyncio.sleep(0.7)
    _wtp_add_bought(name, total)
    _wtp_write_buy(name, total)
    _wtp_record(f"BOUGHT {name} x{qty} for {total} Gold Coin (unit {unit:.2f}, spent {wtp_spent.get()})")
    wtp_status.set(f"BOUGHT {name} for {total}")


async def _wtp_sweep(engine):
    """One pass over every watched item on the open World Trading Post."""
    game = game_hwnd()
    if not game or game not in game_windows():
        wtp_status.set("No game window to work on")
        return
    activate_window(game)
    await asyncio.sleep(0.3)
    _shot, lines = await _read_screen(engine)
    if not _wtp_is_open(lines):
        wtp_status.set("Open the World Trading Post on the active game")
        return
    # A real click on the window title brings the game to the front and gives it
    # keyboard focus (SetForegroundWindow alone is blocked from a background
    # thread), so the typing into Search actually lands. The title is harmless.
    title = _wtp_find(lines, "worldtradingpost") or _wtp_find(lines, "tradingpost")
    if title:
        _wtp_click(_cx(title), _cy(title))
        await asyncio.sleep(0.4)
        _shot, lines = await _read_screen(engine)
    purchase = _wtp_find(lines, "purchase")
    cart_x = _cx(purchase) if purchase else 1386
    targets = [t for t in wtp_targets_list() if t.get("name")]
    if not targets:
        wtp_status.set("Add at least one item")
        wtp_on.clear()
        return
    cap = _wtp_cap()
    for t in targets:
        _wtp_guard()
        if _wtp_bought(t["name"]) >= max(1, t.get("max_qty", 1)):
            continue
        wtp_status.set(f"Looking for {t['name']}…")
        await _wtp_select_tab(engine, t.get("category", ""))
        await _wtp_search(engine, t["name"])
        await _wtp_sort_cheapest(engine)
        _shot, lines = await _read_screen(engine)
        cart = _wtp_find(lines, "purchase")
        cart_x = _cx(cart) if cart else cart_x
        lo = t.get("min", 0) or 0
        hi = t.get("max", 0) or 0
        hi = hi if hi > 0 else 10 ** 12
        # OCR finds the rows and their on-screen positions (names read well).
        # Re-read each matching row's Total Price and Quantity cells MAGNIFIED,
        # where thin numbers like 11 read reliably (the full-screen pass drops
        # them). Unit price = total / quantity.
        named = sorted([r for r in _wtp_rows(lines) if name_matches(r["name"], t["name"])],
                       key=lambda r: r["y"])
        for r in named:
            tot = await _wtp_total_price(engine, r["y"])
            if tot is not None:
                r["total"] = tot
            r["qty"] = await _wtp_quantity(engine, r["y"])
        usable = [r for r in named if r.get("total")]
        for r in usable:
            r["unit"] = r["total"] / max(1, r["qty"])
        matches = sorted([r for r in usable if lo <= r["unit"] <= hi], key=lambda r: r["unit"])
        if not matches:
            msg = f"{t['name']}: none ≤ {hi if hi < 10 ** 12 else '∞'} unit"
            if usable:
                b = min(usable, key=lambda r: r["unit"])
                msg += f" (cheapest {b['total']}/{b['qty']} = unit {b['unit']:.2f})"
            _wtp_record(msg)
            continue
        best = matches[0]
        if cap and (wtp_spent.get() or 0) + (best.get("total") or 0) > cap:
            _wtp_record(f"spend cap {cap} reached - stopping")
            wtp_status.set(f"Spend cap {cap} reached")
            wtp_on.clear()
            return
        await _wtp_buy(engine, best, t, cart_x)
    if wtp_on.is_set():
        wtp_status.set(f"Watching {len(targets)} item(s)…  spent {wtp_spent.get() or 0}")


WTP_TABS = ("Adena", "Equip", "Artifact", "Enchant Scroll", "Supplies", "Misc")
WTP_SCOUT_PAGES = 12   # safety cap on scroll pages (and buys) per tab


def _wtp_scroll_down(ticks=3):
    """Scroll the listing down by turning the wheel over it."""
    _wtp_move(900, 650)
    time.sleep(0.1)
    for _ in range(ticks):
        inp = INPUT(type=INPUT_MOUSE)
        inp.u.mi = MOUSEINPUT(0, 0, ctypes.c_ulong((-120) & 0xFFFFFFFF), MOUSEEVENTF_WHEEL, 0, 0)
        send_inputs([inp])
        time.sleep(0.05)


async def _wtp_refresh(engine):
    """Click the Refresh button, if present, to reload the current tab's list."""
    _shot, lines = await _read_screen(engine)
    btn = _wtp_find(lines, "refresh")
    if btn:
        _wtp_click(_cx(btn), _cy(btn))
        await asyncio.sleep(0.8)


async def _wtp_clear_search(engine):
    """Empty the Search box so the whole tab list shows."""
    _shot, lines = await _read_screen(engine)
    btn = _wtp_find(lines, "search", exact=True)
    if not btn:
        return
    cy = _cy(btn)
    _wtp_click(btn[1] - 200, cy)
    time.sleep(0.12)
    press_key(0x23)          # End
    for _ in range(30):
        press_key(0x08)      # Backspace
    _wtp_click(_cx(btn), cy)  # Search with an empty box = full list
    await asyncio.sleep(0.8)


def _wtp_list_signature(rows):
    """A fingerprint of the visible rows, to tell when scrolling stopped."""
    return tuple((compact(r["name"]), r["total"]) for r in sorted(rows, key=lambda r: r["y"]))


async def _wtp_scout_page(engine, items, cap):
    """Price and buy the first matching row on the current view. Returns 'cap'
    if the spend cap stopped it, 1 if it bought (the list shifts, so the caller
    re-reads), or 0 if nothing on this view matched."""
    _shot, lines = await _read_screen(engine)
    cart = _wtp_find(lines, "purchase")
    cart_x = _cx(cart) if cart else 1386
    for r in sorted(_wtp_rows(lines), key=lambda r: r["y"]):
        item = next((it for it in items if name_matches(r["name"], it["name"])), None)
        if not item or _wtp_bought(item["name"]) >= max(1, item.get("max_qty", 1)):
            continue
        tot = await _wtp_total_price(engine, r["y"])
        if tot is None:
            continue
        qty = await _wtp_quantity(engine, r["y"])
        unit = tot / max(1, qty)
        lo = item.get("min", 0) or 0
        hi = item.get("max", 0) or 0
        hi = hi if hi > 0 else 10 ** 12
        if not (lo <= unit <= hi):
            continue
        if cap and (wtp_spent.get() or 0) + tot > cap:
            _wtp_record(f"spend cap {cap} reached - stopping")
            wtp_status.set(f"Spend cap {cap} reached")
            wtp_on.clear()
            return "cap"
        await _wtp_buy(engine, {"name": r["name"], "y": r["y"], "total": tot,
                                "qty": qty, "unit": unit}, item, cart_x)
        return 1
    return 0


async def _wtp_scout(engine):
    """Scout mode: walk every tab, clear the search, Refresh, scroll the whole
    list, and buy any row that matches a watched item within its price range -
    no per-item search."""
    game = game_hwnd()
    if not game or game not in game_windows():
        wtp_status.set("No game window to work on")
        return
    activate_window(game)
    await asyncio.sleep(0.3)
    _shot, lines = await _read_screen(engine)
    if not _wtp_is_open(lines):
        wtp_status.set("Open the World Trading Post on the active game")
        return
    title = _wtp_find(lines, "worldtradingpost") or _wtp_find(lines, "tradingpost")
    if title:
        _wtp_click(_cx(title), _cy(title))
        await asyncio.sleep(0.4)
    items = [t for t in wtp_targets_list() if t.get("name")]
    if not items:
        wtp_status.set("Add at least one item")
        wtp_on.clear()
        return
    cap = _wtp_cap()
    for tab in WTP_TABS:
        _wtp_guard()
        wtp_status.set(f"Scouting {tab}…")
        _shot, lines = await _read_screen(engine)
        pt = _wtp_tab_point(lines, tab)
        if not pt:
            continue
        _wtp_click(*pt)
        time.sleep(0.12)
        _wtp_click(*pt)
        await asyncio.sleep(0.6)
        await _wtp_clear_search(engine)
        await _wtp_refresh(engine)
        last_sig = None
        for _page in range(WTP_SCOUT_PAGES):
            _wtp_guard()
            for _ in range(WTP_SCOUT_PAGES):   # buy everything matching on this view
                res = await _wtp_scout_page(engine, items, cap)
                if res == "cap":
                    return
                if not res:
                    break
            _shot, lines = await _read_screen(engine)
            sig = _wtp_list_signature(_wtp_rows(lines))
            if sig and sig == last_sig:
                break                 # list didn't move -> bottom of this tab
            last_sig = sig
            _wtp_scroll_down()
            await asyncio.sleep(0.5)
    if wtp_on.is_set():
        wtp_status.set(f"Scouted {len(WTP_TABS)} tabs; spent {wtp_spent.get() or 0}")


def wtp_loop(stop):
    """Background thread: while the sniper is on, sweep the World Trading Post
    every interval. Pauses the random clicker during a sweep and puts the mouse
    back afterwards, like the shop scan."""
    engine = None
    while not stop.is_set():
        if not wtp_on.wait(0.3):
            continue
        if engine is None:
            try:
                engine = create_ocr_engine()
            except Exception:
                wtp_status.set("OCR is not installed (winrt packages)")
                wtp_on.clear()
                continue
        if _typing_lock.locked() or overlay_input_open():
            time.sleep(0.4)
            continue
        was_active, _ = clicker_state.snapshot()
        clicker_state.pause()
        saved = cursor_pos()
        try:
            asyncio.run(_wtp_scout(engine) if _wtp_scout_on() else _wtp_sweep(engine))
        except _WtpAbort as e:
            wtp_status.set(f"Paused: {e}")
            wtp_on.clear()
        except Exception as e:
            wtp_status.set(f"Error: {e}")
            traceback.print_exc()
            wtp_on.clear()
        finally:
            move_mouse(*saved)
            if was_active:
                clicker_state.toggle()
            _wtp_expected[0] = None
        end = time.monotonic() + _wtp_interval()
        while time.monotonic() < end and wtp_on.is_set() and not stop.is_set():
            time.sleep(0.2)


class NamesEditor:
    """Second overlay window with CP_NAME_SLOTS numbered name fields.
    Each field is saved to CP_NAMES_PATH and cp_names as soon as it changes,
    so every position can be edited on its own at any time. Clicking pauses
    while it's open so clicks don't pull focus away from the fields."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        was_active, _ = clicker_state.snapshot()
        self._resume_clicker = was_active
        clicker_state.pause()
        names_editor_open.set()

        top = self.window = tk.Toplevel(o.root)
        top.title("Edit CP")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        self._theme = ScaledTheme(o, layout_value("cp", OVERLAY_SCALE))
        self._build()
        self._grip = ResizeGrip(top, self._theme, lambda: self._theme.scale, self._rescale,
                                "cp", OVERLAY_SCALE_RANGE, step=0.05, proportional=True)

        # Open just right of the main overlay, and take keyboard focus.
        root = o.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        top.after(50, self._focus)

    def _rescale(self, scale):
        self._theme.scale = scale
        for child in self.window.winfo_children():
            if child is not self._grip.widget:
                child.destroy()
        self._build()
        self._grip.restyle(self._theme)

    def _build(self):
        o, top = self._theme, self.window
        o._header(top, "CP", self.close)

        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        body.columnconfigure(1, weight=1)
        self._vars = []
        self._entries = []
        for i, name in enumerate(cp_names.get()):
            tk.Label(body, text=f"{i + 1}", bg=o.BG, fg=o.GOLD, width=2, anchor="w",
                     font=(o.TITLE_FONT, o._font(10)[1])).grid(row=i, column=0, sticky="w",
                                                               pady=o._px(2))
            var = tk.StringVar(value=name)
            entry = tk.Entry(body, textvariable=var, bg=o.FIELD, fg=o.TEXT,
                             insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                             highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                             font=o._font(10), width=22)
            entry.grid(row=i, column=1, sticky="ew", pady=o._px(2), ipady=o._px(3))
            clear = o._close_label(body, lambda v=var, e=entry: (v.set(""), e.focus_set()))
            clear.configure(bg=o.BG)
            clear.grid(row=i, column=2, padx=(o._px(2), 0))
            # Enter moves to the next position; Escape closes the editor.
            entry.bind("<Return>", lambda _e, n=i: self._focus_slot(n + 1))
            entry.bind("<Escape>", lambda _e: self.close())
            var.trace_add("write", lambda *_a, n=i: self._slot_changed(n))
            self._vars.append(var)
            self._entries.append(entry)

        tk.Label(top, text="Changes save automatically", bg=o.BG, fg=o.DIM,
                 font=o._font(8)).pack()
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        # Invite CP merged in here, next to Done.
        o._button(buttons, "Invite CP", invite_cp).pack(
            side="left", fill="x", expand=True, padx=(0, o._px(6)))
        o._button(buttons, "Done", self.close).pack(side="left", fill="x", expand=True)

    def _focus(self):
        self.window.focus_force()
        self._entries[0].focus_set()

    def _focus_slot(self, index):
        entry = self._entries[index % len(self._entries)]
        entry.focus_set()
        entry.icursor("end")

    def lift(self):
        self.window.lift()
        self._focus()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def _slot_changed(self, index):
        names = list(cp_names.get())
        names[index] = self._vars[index].get().strip()
        cp_names.set(names)
        try:
            save_names(CP_NAMES_PATH, names)
        except OSError as e:
            print(f"EDIT CP: could not save position {index + 1}: {e}")

    def close(self):
        names = cp_names.get()
        filled = [f"{i + 1}={n}" for i, n in enumerate(names) if n]
        print(f"EDIT CP: {len(filled)} name(s) set: {', '.join(filled) or 'none'}")
        names_editor_open.clear()
        if self._resume_clicker:
            clicker_state.toggle()
        self.window.destroy()
        self._on_close()


def _import_geonav():
    """tools\\l2_geonav (geodata walking), freshly loaded."""
    sys.path.insert(0, os.path.join(SCRIPT_DIR, "tools"))
    # The tools import this program as random_clicker: let them find the
    # running one instead of loading a second copy.
    sys.modules.setdefault("random_clicker", sys.modules[__name__])
    import importlib
    import l2_geonav
    if getattr(sys, "frozen", False):
        return l2_geonav  # packed in the .exe: it can't change while running
    import l2_geodata
    import l2_minimap
    import l2_route
    import l2_seeing
    importlib.reload(l2_geodata)  # (first: the others below take it in fresh)
    importlib.reload(l2_minimap)  # (the compass: l2_geonav takes it in fresh below)
    importlib.reload(l2_route)  # (long routes)
    importlib.reload(l2_seeing)  # (recording walks to learn from)
    return importlib.reload(l2_geonav)


class SpotsWindow:
    """SPOTS window: up to WALK_SPOT_SLOTS places PATROL walks between, in
    order, round and round. 'Save here' reads /loc in the game and keeps that
    spot (named after the place the game gives, e.g. "Elven Village")."""

    def __init__(self, overlay, on_close, host_top=None, host_body=None):
        self._overlay = overlay
        self._on_close = on_close
        self._saving = None  # the slot being saved right now
        o = overlay
        self._hosted = host_top is not None
        self._o = ScaledTheme(overlay, layout_value("spots", OVERLAY_SCALE))
        if self._hosted:  # embedded in the Routes window's Spots tab
            self.window = host_top
            self._body_parent = host_body
            self._build()
            self._refresh()
            return
        top = self.window = tk.Toplevel(o.root)
        top.title("Spots")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._body_parent = top
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()

    def _build(self):
        o = self._o
        parent = self._body_parent
        if not self._hosted:
            o._header(parent, "Spots", self.close)
        body = tk.Frame(parent, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Patrol walks 1 → 2 → 3 → 4 → 1 ...", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w")
        panel = tk.Frame(body, bg=o.FIELD, padx=o._px(8), pady=o._px(6),
                         highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        panel.pack(fill="x", pady=(o._px(2), 0))
        panel.columnconfigure(1, weight=1)
        self._labels = []
        for i in range(WALK_SPOT_SLOTS):
            tk.Label(panel, text=str(i + 1), bg=o.FIELD, fg=o.GOLD, font=o._font(10)).grid(
                row=i, column=0, sticky="w", padx=(0, o._px(8)))
            label = tk.Label(panel, text="", bg=o.FIELD, fg=o.TEXT, font=o._font(9),
                             anchor="w", width=26)
            label.grid(row=i, column=1, sticky="w")
            o._button(panel, "Save here", lambda n=i: self._save(n)).grid(
                row=i, column=2, padx=(o._px(6), o._px(4)), pady=o._px(2))
            o._button(panel, "Clear", lambda n=i: self._clear(n)).grid(row=i, column=3, pady=o._px(2))
            self._labels.append(label)
        tk.Label(body, text="Stand where you want a spot and press 'Save here' (read from memory). "
                            "'Make trail' plans a walkable trail over the geodata through the spots "
                            "and saves it as a path to walk (WASD) from Paths.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(4), 0))
        buttons = tk.Frame(parent, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Make trail", lambda: make_spots_trail()).pack(
            side="left", fill="x", expand=True, padx=(0, o._px(6)))
        o._button(buttons, "Done", self.close).pack(side="left", fill="x", expand=True)

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        o = self._o
        for i, (label, spot) in enumerate(zip(self._labels, walk_spots.get())):
            if self._saving == i:
                label.configure(text="reading /loc...", fg=o.GOLD)
            elif spot:
                name = spot.get("name") or f"Spot {i + 1}"
                label.configure(text=f"{name}  ({spot['x']:,}, {spot['y']:,})", fg=o.TEXT)
            else:
                label.configure(text="—", fg=o.DIM)
        self.window.after(400, self._refresh)

    def _save(self, i):
        if self._saving is not None:
            return
        game = game_hwnd()
        if game not in game_windows():
            print("SPOTS: click into the game first, then 'Save here'.")
            return
        self._saving = i

        def work():
            try:
                loc = None
                try:  # straight from memory - instant, no /loc, works in Replica
                    import l2_reader
                    rd = l2_reader.Reader(_window_pid(game))
                    rd.open()
                    rd.setup()
                    try:
                        p = rd.location()
                    finally:
                        rd.close()
                    if p is not None:
                        loc = (int(round(p[0])), int(round(p[1])), int(round(p[2])), None)
                except Exception as e:
                    loc = None
                    print(f"SPOTS: memory read unavailable ({e}) - trying /loc")
                if loc is None:  # fall back to typing /loc (also gets the place name)
                    loc = _import_geonav().read_location_now(game, typing_lock=_typing_lock)
                if loc is None:
                    print("SPOTS: couldn't read position (memory needs admin; /loc needs the system window).")
                    return
                x, y, z, name = loc
                spots = list(walk_spots.get())
                spots[i] = {"x": x, "y": y, "z": z, "name": name or f"Spot {i + 1}"}
                save_walk_spots(spots)
                print(f"SPOTS: spot {i + 1} = {spots[i]['name']} ({x}, {y}, {z}).")
            except Exception as e:
                print(f"SPOTS: saving failed - {e}")
            finally:
                self._saving = None

        threading.Thread(target=work, daemon=True).start()

    def _clear(self, i):
        spots = list(walk_spots.get())
        spots[i] = None
        save_walk_spots(spots)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        if not self._hosted and self.window.winfo_exists():
            self.window.destroy()
        self._on_close()


class PathsWindow:
    """PATHS window: record a trail of breadcrumbs as you walk it (sampled
    from the memory reader), and walk a saved trail by itself, round and round.
    Unlike the four patrol spots, a path keeps every turn of the route."""

    def __init__(self, overlay, on_close, host_top=None, host_body=None):
        self._overlay = overlay
        self._on_close = on_close
        try:
            self._geonav = _import_geonav()
        except ImportError as e:
            self._geonav = None
            print(f"PATHS: {e}")
        o = overlay
        self._hosted = host_top is not None
        self._o = ScaledTheme(overlay, layout_value("paths", OVERLAY_SCALE))
        self._shown = None  # the names last drawn (rebuild the rows only when they change)
        self._walk_buttons = {}
        if self._hosted:  # embedded in the Routes window's Paths tab
            self.window = host_top
            self._body_parent = host_body
            self._build()
            self._refresh()
            return
        top = self.window = tk.Toplevel(o.root)
        top.title("Paths")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._body_parent = top
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()

    def _build(self):
        o = self._o
        parent = self._body_parent
        if not self._hosted:
            o._header(parent, "Paths", self.close)
        body = tk.Frame(parent, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Record a trail as you walk it, then walk it by itself.",
                 bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(anchor="w")
        rec = tk.Frame(body, bg=o.BG)
        rec.pack(fill="x", pady=(o._px(4), 0))
        tk.Label(rec, text="Name", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(6)))
        self._name = tk.Entry(rec, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                              font=o._font(9), width=14, highlightthickness=1,
                              highlightbackground=o.FIELD_BORDER)
        self._name.pack(side="left", fill="x", expand=True, padx=(0, o._px(6)))
        self._record_button = o._button(rec, "Record", self._toggle_record)
        self._record_button.pack(side="left")
        steer = tk.Frame(body, bg=o.BG)
        steer.pack(fill="x", pady=(o._px(4), 0))
        self._wasd_button = o._button(steer, "WASD steer: off", self._toggle_wasd)
        self._wasd_button.pack(side="left")
        self._fight_button = o._button(steer, "Pause for fights: on", self._toggle_fight)
        self._fight_button.pack(side="left", padx=(o._px(8), 0))
        wrow = tk.Frame(body, bg=o.BG)
        wrow.pack(fill="x", pady=(o._px(4), 0))
        o._button(wrow, "Add target", lambda: add_wanted_type()).pack(side="left", padx=(0, o._px(6)))
        o._button(wrow, "Clear", lambda: clear_wanted_types()).pack(side="left", padx=(0, o._px(6)))
        self._wanted = tk.Label(wrow, text="", bg=o.BG, fg=o.GOLD, font=o._font(8))
        self._wanted.pack(side="left")
        # Attack-when-next-to-it: which action-bar key selects the nearest
        # target, and which attacks it. Confirmed against memory before swinging.
        krow = tk.Frame(body, bg=o.BG)
        krow.pack(fill="x", pady=(o._px(4), 0))
        tk.Label(krow, text="Target key", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(4)))
        self._target_key = tk.Entry(krow, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                                    font=o._font(9), width=4, highlightthickness=1,
                                    highlightbackground=o.FIELD_BORDER, justify="center")
        self._target_key.insert(0, hunt_target_key.get() or "")
        self._target_key.pack(side="left", padx=(0, o._px(10)))
        tk.Label(krow, text="Attack key", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(4)))
        self._attack_key = tk.Entry(krow, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                                    font=o._font(9), width=4, highlightthickness=1,
                                    highlightbackground=o.FIELD_BORDER, justify="center")
        self._attack_key.insert(0, hunt_attack_key.get() or "")
        self._attack_key.pack(side="left")
        for e in (self._target_key, self._attack_key):
            e.bind("<FocusOut>", lambda _ev: self._save_keys())
            e.bind("<Return>", lambda _ev: self._save_keys())
        srow = tk.Frame(body, bg=o.BG)
        srow.pack(fill="x", pady=(o._px(4), 0))
        self._range_label = tk.Label(srow, text="Attack range: 100", bg=o.BG, fg=o.LABEL,
                                     font=o._font(9), width=16, anchor="w")
        self._range_label.pack(side="left")
        self._range = tk.Scale(srow, from_=0, to=400, orient="horizontal", resolution=10,
                               showvalue=False, bg=o.BG, fg=o.TEXT, troughcolor=o.FIELD,
                               highlightthickness=0, bd=0, sliderrelief="flat",
                               activebackground=o.GOLD, command=self._range_changed)
        self._range.set(int(hunt_range.get() or HUNT_RANGE_DEFAULT))
        self._range.pack(side="left", fill="x", expand=True)
        tk.Label(body, text="Leave the keys blank to skip. The character attacks a wanted monster "
                            "within Attack range: Target key picks the nearest, then Attack key "
                            "swings (keep Pause for fights on). Range 0 = don't attack.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(2), 0))
        self._rows = tk.Frame(body, bg=o.FIELD, padx=o._px(8), pady=o._px(6),
                              highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        self._rows.pack(fill="x", pady=(o._px(6), 0))
        self._rows.columnconfigure(0, weight=1)
        tk.Label(body, text="Stand at the start, press Record, walk the route, press Record again "
                            "to save. Walking a path needs the memory reader (run as administrator).",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(4), 0))
        buttons = tk.Frame(parent, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")

    def _toggle_record(self):
        record_path_toggle(self._name.get())

    def _toggle_wasd(self):
        (wasd_steer.clear if wasd_steer.is_set() else wasd_steer.set)()

    def _toggle_fight(self):
        (pause_for_fights.clear if pause_for_fights.is_set() else pause_for_fights.set)()

    def _range_changed(self, value):
        v = float(value)
        hunt_range.set(v)
        self._range_label.configure(text=f"Attack range: {int(v)}")
        if getattr(self, "_range_save_after", None):
            self.window.after_cancel(self._range_save_after)
        self._range_save_after = self.window.after(400, _save_hunt_keys)  # debounce while dragging

    def _save_keys(self):
        for entry, store, name in ((self._target_key, hunt_target_key, "Target"),
                                   (self._attack_key, hunt_attack_key, "Attack")):
            text = entry.get().strip()
            if text and spam_key_vk(text) is None:
                print(f"PATHS: {name} key '{text}' isn't a key I can press - cleared.")
                text = ""
                entry.delete(0, "end")
            store.set(text)
        _save_hunt_keys()

    def _rebuild_rows(self, names):
        for w in self._rows.winfo_children():
            w.destroy()
        th = self._rows and self._o
        self._walk_buttons = {}
        if not names:
            tk.Label(self._rows, text="no saved paths yet", bg=th.FIELD, fg=th.DIM,
                     font=th._font(9)).grid(row=0, column=0, sticky="w")
            return
        for i, name in enumerate(names):
            lbl = tk.Label(self._rows, text=name, bg=th.FIELD, fg=th.TEXT, font=th._font(9),
                           anchor="w", width=20)
            lbl.grid(row=i, column=0, sticky="we")
            wb = th._button(self._rows, "Walk", lambda n=name: walk_path(n))
            wb.grid(row=i, column=1, padx=(th._px(6), th._px(4)), pady=th._px(2))
            th._button(self._rows, "Delete", lambda n=name: self._delete(n)).grid(
                row=i, column=2, pady=th._px(2))
            self._walk_buttons[name] = (lbl, wb)

    def _delete(self, name):
        if not self._geonav:
            return
        if geowalk_on.is_set() and geowalk_mode.get() == "path" and geowalk_path_name.get() == name:
            geowalk_on.clear()
        self._geonav.delete_path(name)
        self._shown = None  # redraw the list

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        names = self._geonav.list_paths() if self._geonav else []
        if names != self._shown:
            self._shown = names
            self._rebuild_rows(names)
        self._record_button.configure(text="Stop" if recording_path.is_set() else "Record",
                                      fg=th.GOLD if recording_path.is_set() else th.BUTTON_TEXT)
        self._wasd_button.configure(text="WASD steer: on" if wasd_steer.is_set() else "WASD steer: off",
                                    fg=th.GOLD if wasd_steer.is_set() else th.BUTTON_TEXT)
        self._fight_button.configure(
            text="Pause for fights: on" if pause_for_fights.is_set() else "Pause for fights: off",
            fg=th.GOLD if pause_for_fights.is_set() else th.BUTTON_TEXT)
        self._wanted.configure(text=(f"go for types {sorted(wanted_types)}" if wanted_types
                                     else "go for any monster"))
        active = geowalk_path_name.get() if (geowalk_on.is_set() and geowalk_mode.get() == "path") else None
        for name, (lbl, wb) in self._walk_buttons.items():
            wb.configure(text="Stop" if name == active else "Walk")
            lbl.configure(fg=th.GOLD if name == active else th.TEXT)
        self.window.after(400, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        if not self._hosted and self.window.winfo_exists():
            self.window.destroy()
        self._on_close()


class ActionsWindow:
    """ACTIONS window: the combat auto-toggles - Retaliate, A. Ress (accept
    resurrection), A. Party (accept party invites) and P. Ress (party ress) -
    each on/off, in one popup off the Actions button."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Actions")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        th = self._o = ScaledTheme(overlay, layout_value("actions", OVERLAY_SCALE))
        th._header(top, "Actions", self.close)
        body = tk.Frame(top, bg=o.BG, padx=th._px(12), pady=th._px(8))
        body.pack(fill="x")
        self._toggles = []  # (button, on-event, label)
        for label, fn, ev in (("Retaliate", retaliate, retaliate_on),
                               ("A. Ress", auto_ress, ress_on),
                               ("A. Party", auto_party, party_on),
                               ("P. Ress", party_ress, party_ress_on),
                               ("WhatsApp", wa_alerts, wa_alerts_on)):
            b = th._button(body, label, fn)
            b.pack(fill="x", pady=(0, th._px(4)))
            self._toggles.append((b, ev, label))
        # WhatsApp alerts need to know where the party window is: learn it once.
        th._button(body, "Set party area", self._set_party_area).pack(
            fill="x", pady=(th._px(6), th._px(2)))
        self._wa_note = tk.Label(body, text=self._party_area_text(), bg=o.BG, fg=o.DIM,
                                 font=th._font(8), wraplength=th._px(220), justify="left")
        self._wa_note.pack(fill="x")
        buttons = tk.Frame(top, bg=o.BG, padx=th._px(12))
        buttons.pack(fill="x", pady=(th._px(2), th._px(10)))
        th._button(buttons, "Done", self.close).pack(fill="x")
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()

    def _party_area_text(self):
        return ("Party area: set. Dock the party window on the left with HP/MP bars; "
                "re-set it if you move it."
                if party_cal.get() else
                "Party area: NOT set - open your party (members alive) and click Set party area.")

    def _set_party_area(self):
        ok, msg = set_party_area()
        if self.window.winfo_exists():
            self._wa_note.configure(text=msg, fg=self._o.GOLD if ok else self._o.RED)
            self._refresh()

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        for b, ev, label in self._toggles:
            if ev.is_set():
                b.configure(text=f"■  Stop {label.lower()}", fg=th.RED)
            else:
                b.configure(text=label, fg=th.TEXT)
        self.window.after(300, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        if self.window.winfo_exists():
            self.window.destroy()
        self._on_close()


# ---- AI: the learning agent (L2AgentApp, a separate program) ----
# It watches the screen and your keys and mouse while you play ("Record me"), trains a model to
# play like you, plays by itself, and learns from its own results (XP gained, damage, deaths).
# It is a big program of its own (PyTorch, ~4 GB), so - like L2 Trainer - it is not packed into
# this .exe: the AI window only starts and stops its commands and shows what it says.
AI_CONFIG_PATH = os.path.join(SCRIPT_DIR, "ai_agent.json")  # optional: {"path": "...\\L2AgentApp.exe"}
AI_PLACES = (os.path.join(SCRIPT_DIR, "L2AgentApp", "L2AgentApp.exe"),
             r"C:\new\L2AgentApp\L2AgentApp.exe")
ai_lock = threading.Lock()
ai_process = LatestValue()  # the agent command that is running (a subprocess.Popen), if any
ai_task = LatestValue()     # its name, e.g. "Play"
ai_line = LatestValue()     # the last line it printed


def ai_exe():
    """Where L2AgentApp.exe is: the path in ai_agent.json, else next to this program."""
    places = AI_PLACES
    try:
        with open(AI_CONFIG_PATH, encoding="utf-8") as f:
            places = (json.load(f)["path"],) + AI_PLACES
    except (OSError, ValueError, KeyError, TypeError):
        pass
    for place in places:
        if os.path.isfile(place):
            return place
    return None


def ai_running():
    process = ai_process.get()
    return bool(process and process.poll() is None)


def ai_start(name, args):
    """Start one agent command (one at a time) on the game that was last in front."""
    exe = ai_exe()
    if not exe:
        ai_line.set("L2AgentApp.exe not found: put the L2AgentApp folder next to L2 Helper, "
                    "or its path in ai_agent.json.")
        return False
    with ai_lock:
        if ai_running():
            ai_line.set(f"{ai_task.get()} is still running - stop it first.")
            return False
        # The game that was last in front; if that wasn't a game, the agent finds one by title.
        game = game_hwnd()
        window = ["--hwnd", str(game)] if game in game_windows() else []
        try:
            process = subprocess.Popen(
                [exe] + window + list(args), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding="utf-8", errors="replace",
                creationflags=subprocess.CREATE_NO_WINDOW)
        except OSError as error:
            ai_line.set(f"Couldn't start the agent: {error}")
            return False
        ai_process.set(process)
        ai_task.set(name)
        ai_line.set("starting…")

    def read_output():
        for line in process.stdout:
            if line.strip():
                ai_line.set(line.strip())

    threading.Thread(target=read_output, name="ai-output", daemon=True).start()
    return True


def ai_stop():
    """Stop the running agent command: ask it nicely (it releases its keys and saves), and
    end it if it hasn't gone after 3 seconds (training has nothing to save mid-way)."""
    process = ai_process.get()
    if not (process and process.poll() is None):
        return
    try:  # the agent looks for this file in its data folder, beside its program folder
        open(os.path.join(os.path.dirname(os.path.dirname(process.args[0])), "stop.flag"),
             "w").close()
    except OSError:
        pass

    def finish():
        try:
            process.wait(3)
        except subprocess.TimeoutExpired:
            process.kill()

    threading.Thread(target=finish, name="ai-stop", daemon=True).start()


class AIWindow:
    """AI window: the learning agent's steps, in order - Calibrate bars (mark HP / MP / CP /
    EXP / target once), Record me (it watches you play), Train, Play (it plays, only while the
    game is in front), Improve (it learns from its own play), Auto (Play + Improve, repeated) -
    with Stop and the agent's latest line underneath. In the game: Scroll Lock stops Record /
    Play, Pause pauses them."""

    STEPS = (("1. Calibrate bars", "Calibrate", ("calibrate",)),
             ("Check bars", "Check bars", ("stats",)),
             ("2. Record me", "Record", ("record",)),
             ("3. Train", "Train", ("train",)),
             ("4. Play", "Play", ("play",)),
             ("5. Improve", "Improve", ("improve",)),
             ("Auto: play + improve", "Auto", ("auto",)))

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("AI")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        th = self._o = ScaledTheme(overlay, layout_value("ai", OVERLAY_SCALE))
        th._header(top, "AI", self.close)
        body = tk.Frame(top, bg=o.BG, padx=th._px(12), pady=th._px(8))
        body.pack(fill="x")
        self._buttons = []  # (button, label, task name)
        for label, name, args in self.STEPS:
            b = th._button(body, label, lambda name=name, args=args: ai_start(name, args))
            b.pack(fill="x", pady=(0, th._px(4)))
            self._buttons.append((b, label, name))
        th._button(body, "■  Stop", ai_stop, dim=True).pack(fill="x", pady=(th._px(4), 0))
        self._status = tk.Label(body, text="", bg=o.BG, fg=o.DIM, font=th._font(8), anchor="nw",
                                justify="left", wraplength=th._px(230), height=4)
        self._status.pack(fill="x", pady=(th._px(8), 0))
        buttons = tk.Frame(top, bg=o.BG, padx=th._px(12))
        buttons.pack(fill="x", pady=(th._px(2), th._px(10)))
        th._button(buttons, "Done", self.close).pack(fill="x")
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        running, task = ai_running(), ai_task.get()
        for b, label, name in self._buttons:
            on = running and name == task
            b.configure(text=f"●  {label}" if on else label, fg=th.GOLD if on else th.TEXT)
        line = ai_line.get() or "Work through the steps from the top."
        self._status.configure(text=f"{task}: {line}" if running else line)
        self.window.after(300, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        """Closing the window leaves a running command running (the AI tile stays lit)."""
        if self.window.winfo_exists():
            self.window.destroy()
        self._on_close()


class RoutesWindow:
    """ROUTES window: Spots (the patrol waypoints) and Paths (recorded trails)
    together, switched by the two tabs at the top - one button on the panel."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Routes")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        th = self._o = ScaledTheme(overlay, layout_value("routes", OVERLAY_SCALE))
        th._header(top, "Routes", self.close)
        tabs = tk.Frame(top, bg=o.BG, padx=th._px(12), pady=th._px(2))
        tabs.pack(fill="x")
        self._spots_frame = tk.Frame(top, bg=o.BG)
        self._paths_frame = tk.Frame(top, bg=o.BG)
        self._tab = tk.StringVar(value="spots")
        self._spots_tab = th._button(tabs, "Spots", lambda: self._show("spots"))
        self._spots_tab.pack(side="left", fill="x", expand=True, padx=(0, th._px(6)))
        self._paths_tab = th._button(tabs, "Paths", lambda: self._show("paths"))
        self._paths_tab.pack(side="left", fill="x", expand=True)
        self._spots = SpotsWindow(overlay, self.close, host_top=top, host_body=self._spots_frame)
        self._paths = PathsWindow(overlay, self.close, host_top=top, host_body=self._paths_frame)
        self._show("spots")
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")

    def _show(self, which):
        self._tab.set(which)
        self._spots_frame.pack_forget()
        self._paths_frame.pack_forget()
        (self._spots_frame if which == "spots" else self._paths_frame).pack(fill="x")

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        if self.window.winfo_exists():
            self.window.destroy()
        self._on_close()


def zone_map_loop(stop_event):
    """While the Hunt Zone window is open, read the character and the nearby
    monsters from the front game's memory, for the window's top-down map."""
    name_map, last_name_scan = {}, 0.0  # cid->name for the Follow pick list
    while not stop_event.is_set():
        try:
            if not (zone_map_open.get() or follow_map_open.get()):
                zone_map_data.set(None)
            else:
                reader = _game_reader()
                loc = reader.location() if reader else None
                if not loc:
                    zone_map_data.set(None)
                else:
                    want = set(wanted_types)
                    actors = []
                    for info in (reader.actor_info(a) for a in reader.actors()):
                        pos, cid = info.get("pos"), info.get("cid")
                        if not pos or cid in (None, -1, 0):
                            continue
                        kind = "wanted" if (want and info.get("type") in want) else "npc"
                        actors.append((float(pos[0]), float(pos[1]), kind))
                    # Follow: the live list of nearby characters (for the window's
                    # pick list) and the live position of the one we hunt near -
                    # built here in the background thread from a single scan, never
                    # in the Tk GUI thread, where a heavy memory scan froze the
                    # whole helper the moment the Follow window opened.
                    anchor = None
                    if follow_map_open.get():
                        acid = follow_anchor.get()
                        # Names come from one periodic bulk scan (enumerate_names,
                        # numpy-vectorised, ~5 s) cached here, NOT a per-id memory
                        # scan each tick: name_for_cid costs 0.2-2.5 s per unseen
                        # id, so the old way stalled the first open for seconds x
                        # the players nearby. players_near itself is cheap.
                        now = time.monotonic()
                        if not name_map or now - last_name_scan >= NAME_MAP_INTERVAL:
                            try:
                                m = reader.enumerate_names()
                            except Exception:
                                m = {}
                            if m:
                                name_map = m
                            last_name_scan = now
                        people = []
                        try:
                            for dist, info in reader.players_near():
                                cid = info.get("cid")
                                if cid in (None, -1, 0):
                                    continue
                                c32 = cid & 0xFFFFFFFF
                                name = (name_map.get(c32) or reader._cid_names.get(c32)
                                        or f"cid {c32}")
                                people.append((dist, name, c32))
                                if acid is not None and c32 == acid and info.get("pos"):
                                    anchor = (float(info["pos"][0]), float(info["pos"][1]))
                        except Exception:
                            people = []
                        follow_players.set(people)
                    zone_map_data.set({"char": (float(loc[0]), float(loc[1])),
                                       "center": geowalk_zone_center.get(),
                                       "anchor": anchor, "actors": actors})
        except Exception:
            pass
        stop_event.wait(ZONE_MAP_INTERVAL)


class ZoneWindow:
    """HUNT ZONE window: roam only within a radius of where you stand, so Auto
    Hunt keeps to one area. Stand at the centre, set a radius, press Start here."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Hunt Zone")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("zone", OVERLAY_SCALE))
        zone_map_open.set(True)
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()
        self._draw_map()

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Hunt Zone", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Roam only within a radius of where you stand.",
                 bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(anchor="w")
        row = tk.Frame(body, bg=o.BG)
        row.pack(fill="x", pady=(o._px(4), 0))
        tk.Label(row, text="Radius", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(6)))
        o._button(row, "−", lambda: self._bump(-100)).pack(side="left", padx=(0, o._px(3)))
        self._radius = tk.Entry(row, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                                font=o._font(9), width=6, justify="center", highlightthickness=1,
                                highlightbackground=o.FIELD_BORDER)
        self._radius.insert(0, f"{zone_radius_value.get():.0f}")
        self._radius.pack(side="left", padx=(0, o._px(3)))
        o._button(row, "+", lambda: self._bump(100)).pack(side="left", padx=(0, o._px(6)))
        tk.Label(row, text="units", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")
        # Live top-down map of the zone and the monsters around you.
        s = o._px(240)
        self._map = tk.Canvas(body, width=s, height=s, bg=o.FIELD, highlightthickness=1,
                              highlightbackground=o.FIELD_BORDER, bd=0)
        self._map.pack(pady=(o._px(8), 0))
        self._count = tk.Label(body, text="", bg=o.BG, fg=o.GOLD, font=o._font(8))
        self._count.pack(anchor="w", pady=(o._px(2), 0))
        self._start_button = o._button(body, "Start here", self._toggle)
        self._start_button.pack(anchor="w", pady=(o._px(6), 0))
        self._ai_button = o._button(body, "AI Hunt (gemma3)", self._toggle_ai)
        self._ai_button.pack(anchor="w", pady=(o._px(4), 0))
        tk.Label(body, text="AI Hunt: a local gemma3 model decides whether to keep hunting here or move to one "
                 "of your saved SPOTS when an area empties out. Keep Ollama running with gemma3.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(280),
                 justify="left").pack(anchor="w", pady=(o._px(2), 0))
        # Skills: gemma3 learns the class's skills; the helper casts them on cooldown while a target is up.
        srow = tk.Frame(body, bg=o.BG)
        srow.pack(fill="x", pady=(o._px(8), 0))
        tk.Label(srow, text="Class", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(side="left", padx=(0, o._px(6)))
        self._class = tk.Entry(srow, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                               font=o._font(9), width=14, justify="center", highlightthickness=1,
                               highlightbackground=o.FIELD_BORDER)
        self._class.insert(0, skillbook_class.get() or "")
        self._class.pack(side="left", padx=(0, o._px(6)))
        o._button(srow, "Learn skills (gemma3)", self._learn_skills).pack(side="left")
        self._skills_toggle = o._button(body, "Use skills while hunting", self._toggle_skills)
        self._skills_toggle.pack(anchor="w", pady=(o._px(4), 0))
        self._skills_status = tk.Label(body, text=self._skills_text(), bg=o.BG, fg=o.GOLD, font=o._font(8),
                                       wraplength=o._px(280), justify="left")
        self._skills_status.pack(anchor="w", pady=(o._px(2), 0))
        tk.Label(body, text="Go only for certain monsters: target one and Add it (leave empty for any).",
                 bg=o.BG, fg=o.LABEL, font=o._font(8), wraplength=o._px(280),
                 justify="left").pack(anchor="w", pady=(o._px(6), 0))
        wrow = tk.Frame(body, bg=o.BG)
        wrow.pack(fill="x", pady=(o._px(2), 0))
        o._button(wrow, "Add target", lambda: add_wanted_type()).pack(side="left", padx=(0, o._px(6)))
        o._button(wrow, "Clear", lambda: clear_wanted_types()).pack(side="left")
        self._wanted = tk.Label(body, text="", bg=o.BG, fg=o.GOLD, font=o._font(8),
                                wraplength=o._px(280), justify="left")
        self._wanted.pack(anchor="w", pady=(o._px(2), 0))
        self._status = tk.Label(body, text="", bg=o.BG, fg=o.DIM, font=o._font(8),
                                wraplength=o._px(280), justify="left")
        self._status.pack(anchor="w", pady=(o._px(4), 0))
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")

    def _toggle(self):
        hunt_zone(self._radius.get())

    def _toggle_ai(self):
        hunt_ai(self._radius.get())

    def _skills_text(self):
        n = len(skillbook.get() or [])
        if not n:
            return "No skills yet - type your class and press Learn skills."
        return f"{n} skills ({skillbook_class.get() or '?'}); casting {'ON' if rotation_on.is_set() else 'off'}."

    def _learn_skills(self):
        cls = (self._class.get() or "").strip()
        if not cls:
            print("SKILLS: type your class first (e.g. Spellsinger).")
            return
        keys = ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "1", "2", "3", "4", "5"]
        self._skills_status.config(text=f"Learning {cls} skills from gemma3...")

        def done(skills):
            try:
                self.window.after(0, lambda: self.window.winfo_exists()
                                  and self._skills_status.config(text=self._skills_text()))
            except Exception:
                pass

        learn_skills(cls, keys, done=done)

    def _toggle_skills(self):
        toggle_skill_rotation()
        try:
            self._skills_status.config(text=self._skills_text())
        except Exception:
            pass

    def _bump(self, delta):
        """The - / + buttons: change the radius and keep it 100..5000."""
        try:
            value = float(self._radius.get())
        except (TypeError, ValueError):
            value = zone_radius_value.get() or 800.0
        value = max(100.0, min(5000.0, round(value + delta)))
        self._radius.delete(0, "end")
        self._radius.insert(0, f"{value:.0f}")
        zone_radius_value.set(value)

    def _draw_map(self):
        """Top-down map: the zone circle (the radius typed), your character and
        the monsters around you, from world coordinates - no camera, no minimap."""
        if not self.window.winfo_exists():
            return
        o, cv = self._o, self._map
        cv.delete("all")
        s = int(cv["width"])
        mid = s / 2
        try:
            radius = max(100.0, min(5000.0, float(self._radius.get())))
        except (TypeError, ValueError):
            radius = zone_radius_value.get() or 800.0
        data = zone_map_data.get()
        if not data:
            cv.create_text(mid, mid, text="click into the game", fill=o.DIM, font=o._font(8))
            self._count.configure(text="")
            self.window.after(200, self._draw_map)
            return
        running = data.get("center") is not None
        center = data.get("center") or data["char"]
        ppu = (mid - o._px(8)) / (radius * 1.35)  # fit the circle with a margin

        def topx(wx, wy):
            return mid + (wx - center[0]) * ppu, mid - (wy - center[1]) * ppu

        rr = radius * ppu
        cv.create_oval(mid - rr / 2, mid - rr / 2, mid + rr / 2, mid + rr / 2,
                       outline=o.FIELD_BORDER)  # faint half-radius ring
        cv.create_oval(mid - rr, mid - rr, mid + rr, mid + rr, outline=o.GOLD, width=2)
        inzone = 0
        for ax, ay, kind in data["actors"]:
            x, y = topx(ax, ay)
            if not (0 <= x <= s and 0 <= y <= s):
                continue
            within = math.dist((ax, ay), center) <= radius
            inzone += within and kind == "wanted" if wanted_types else within
            col = o.GOLD if kind == "wanted" else (o.TEXT if within else o.DIM)
            r2 = 3 if kind == "wanted" else 2
            cv.create_oval(x - r2, y - r2, x + r2, y + r2, fill=col, outline="")
        cx, cy = topx(*data["char"])
        cv.create_line(cx - 5, cy + 5, cx, cy - 6, cx + 5, cy + 5, cx, cy + 2,
                       fill=o.GREEN, width=2)  # a little character marker
        cv.create_text(o._px(5), s - o._px(4), anchor="sw", text=f"{radius:.0f}u",
                       fill=o.LABEL, font=o._font(8))
        what = "wanted monsters" if wanted_types else "monsters"
        self._count.configure(text=f"{inzone} {what} in the zone"
                              + ("" if running else "  (centred on you)"))
        self.window.after(200, self._draw_map)

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        on = geowalk_on.is_set() and geowalk_mode.get() == "zone"
        self._start_button.configure(text="Stop" if on else "Start here",
                                     fg=th.GOLD if on else th.BUTTON_TEXT)
        self._wanted.configure(text=(f"wanted monster types: {sorted(wanted_types)}"
                                     if wanted_types else "wanted: any monster"))
        if on and geowalk_zone_radius.get():
            self._status.configure(text=f"roaming within {geowalk_zone_radius.get():.0f} units of the centre")
        else:
            self._status.configure(text="stand at the centre, set a radius, then Start here")
        self.window.after(400, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        zone_map_open.set(False)
        self.window.destroy()
        self._on_close()


class FollowWindow:
    """FOLLOW window: hunt within a radius of another character that moves
    around. Pick a nearby character, set a radius, Start - the zone slides along
    with them (their live memory position), so your char keeps killing near them."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Follow")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("zone", OVERLAY_SCALE))
        self._names = []  # [(name, cid)] currently listed
        follow_map_open.set(True)
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()
        self._draw_map()

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Follow", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Hunt within a radius of another character, wherever they go.",
                 bg=o.BG, fg=o.LABEL, font=o._font(9), wraplength=o._px(280),
                 justify="left").pack(anchor="w")
        # Nearby characters to follow.
        tk.Label(body, text="Nearby characters", bg=o.BG, fg=o.GOLD, font=o._font(9)).pack(
            anchor="w", pady=(o._px(6), o._px(2)))
        self._list = tk.Listbox(body, height=5, bg=o.FIELD, fg=o.TEXT, font=o._font(9),
                                relief="flat", highlightthickness=1, selectmode="browse",
                                highlightbackground=o.FIELD_BORDER, selectbackground=o.GOLD,
                                selectforeground=o.BG, activestyle="none", exportselection=False)
        self._list.pack(fill="x")
        self._list.bind("<<ListboxSelect>>", self._pick)
        o._button(body, "Refresh list", self._reload_list).pack(anchor="w", pady=(o._px(3), 0))
        self._chosen = tk.Label(body, text="No character chosen", bg=o.BG, fg=o.DIM,
                                font=o._font(8), wraplength=o._px(280), justify="left")
        self._chosen.pack(anchor="w", pady=(o._px(3), 0))
        # Radius (shared with Hunt Zone).
        row = tk.Frame(body, bg=o.BG)
        row.pack(fill="x", pady=(o._px(6), 0))
        tk.Label(row, text="Radius", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(6)))
        o._button(row, "−", lambda: self._bump(-100)).pack(side="left", padx=(0, o._px(3)))
        self._radius = tk.Entry(row, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                                font=o._font(9), width=6, justify="center", highlightthickness=1,
                                highlightbackground=o.FIELD_BORDER)
        self._radius.insert(0, f"{zone_radius_value.get():.0f}")
        self._radius.pack(side="left", padx=(0, o._px(3)))
        o._button(row, "+", lambda: self._bump(100)).pack(side="left", padx=(0, o._px(6)))
        tk.Label(row, text="units", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")
        # Live top-down map, centred on the chosen character.
        s = o._px(240)
        self._map = tk.Canvas(body, width=s, height=s, bg=o.FIELD, highlightthickness=1,
                              highlightbackground=o.FIELD_BORDER, bd=0)
        self._map.pack(pady=(o._px(8), 0))
        self._count = tk.Label(body, text="", bg=o.BG, fg=o.GOLD, font=o._font(8))
        self._count.pack(anchor="w", pady=(o._px(2), 0))
        self._start_button = o._button(body, "Start", self._toggle)
        self._start_button.pack(anchor="w", pady=(o._px(6), 0))
        tk.Label(body, text="Go only for certain monsters: target one and Add it (leave empty for any).",
                 bg=o.BG, fg=o.LABEL, font=o._font(8), wraplength=o._px(280),
                 justify="left").pack(anchor="w", pady=(o._px(6), 0))
        wrow = tk.Frame(body, bg=o.BG)
        wrow.pack(fill="x", pady=(o._px(2), 0))
        o._button(wrow, "Add target", lambda: add_wanted_type()).pack(side="left", padx=(0, o._px(6)))
        o._button(wrow, "Clear", lambda: clear_wanted_types()).pack(side="left")
        self._wanted = tk.Label(body, text="", bg=o.BG, fg=o.GOLD, font=o._font(8),
                                wraplength=o._px(280), justify="left")
        self._wanted.pack(anchor="w", pady=(o._px(2), 0))
        self._status = tk.Label(body, text="", bg=o.BG, fg=o.DIM, font=o._font(8),
                                wraplength=o._px(280), justify="left")
        self._status.pack(anchor="w", pady=(o._px(4), 0))
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")
        self._reload_list()

    def _reload_list(self, force=False):
        """Repopulate the nearby-characters list from memory (keeping the chosen
        one selected). Rebuilt only when the set of characters changes, so a
        periodic refresh never fights your click."""
        if not self.window.winfo_exists():
            return
        chosen = follow_anchor.get()
        people = follow_players.get() or []  # built in the background map loop, not here
        names = [(nm, cid) for _d, nm, cid in people]
        if not force and [c for _n, c in names] == [c for _n, c in self._names]:
            return  # same characters listed - leave the rows (and selection) alone
        self._names = names
        self._list.delete(0, "end")
        for dist, nm, cid in people:
            self._list.insert("end", f"{nm}  ·  {dist:.0f}u")
            if cid == chosen:
                self._list.selection_clear(0, "end")
                self._list.selection_set("end")
        if not people:
            self._list.insert("end", "(none in range - click into the game)")

    def _pick(self, _e=None):
        sel = self._list.curselection()
        if not sel or sel[0] >= len(self._names):
            return
        name, cid = self._names[sel[0]]
        follow_anchor.set(cid)
        follow_anchor_name.set(name)
        self._chosen.configure(text=f"Following: {name}", fg=self._o.GOLD)

    def _toggle(self):
        hunt_follow(self._radius.get())

    def _bump(self, delta):
        try:
            value = float(self._radius.get())
        except (TypeError, ValueError):
            value = zone_radius_value.get() or 800.0
        value = max(100.0, min(5000.0, round(value + delta)))
        self._radius.delete(0, "end")
        self._radius.insert(0, f"{value:.0f}")
        zone_radius_value.set(value)

    def _draw_map(self):
        """Top-down map centred on the chosen character: the radius ring around
        them, nearby monsters, and your own character - from world coordinates."""
        if not self.window.winfo_exists():
            return
        o, cv = self._o, self._map
        cv.delete("all")
        s = int(cv["width"])
        mid = s / 2
        try:
            radius = max(100.0, min(5000.0, float(self._radius.get())))
        except (TypeError, ValueError):
            radius = zone_radius_value.get() or 800.0
        data = zone_map_data.get()
        if not data:
            cv.create_text(mid, mid, text="click into the game", fill=o.DIM, font=o._font(8))
            self._count.configure(text="")
            self.window.after(200, self._draw_map)
            return
        # Centre on the followed character (running zone centre, else live anchor,
        # else your own position as a fallback).
        center = data.get("center") or data.get("anchor") or data["char"]
        have_anchor = (data.get("center") or data.get("anchor")) is not None
        ppu = (mid - o._px(8)) / (radius * 1.35)

        def topx(wx, wy):
            return mid + (wx - center[0]) * ppu, mid - (wy - center[1]) * ppu

        rr = radius * ppu
        cv.create_oval(mid - rr / 2, mid - rr / 2, mid + rr / 2, mid + rr / 2,
                       outline=o.FIELD_BORDER)
        cv.create_oval(mid - rr, mid - rr, mid + rr, mid + rr, outline=o.GOLD, width=2)
        inzone = 0
        for ax, ay, kind in data["actors"]:
            x, y = topx(ax, ay)
            if not (0 <= x <= s and 0 <= y <= s):
                continue
            within = math.dist((ax, ay), center) <= radius
            inzone += within and kind == "wanted" if wanted_types else within
            col = o.GOLD if kind == "wanted" else (o.TEXT if within else o.DIM)
            r2 = 3 if kind == "wanted" else 2
            cv.create_oval(x - r2, y - r2, x + r2, y + r2, fill=col, outline="")
        # The followed character at the centre (a gold diamond), and you (green).
        if have_anchor:
            cx, cy = topx(*center)
            cv.create_polygon(cx, cy - 6, cx + 6, cy, cx, cy + 6, cx - 6, cy,
                              fill=o.GOLD, outline=o.BG)
        yx, yy = topx(*data["char"])
        cv.create_line(yx - 5, yy + 5, yx, yy - 6, yx + 5, yy + 5, yx, yy + 2,
                       fill=o.GREEN, width=2)
        cv.create_text(o._px(5), s - o._px(4), anchor="sw", text=f"{radius:.0f}u",
                       fill=o.LABEL, font=o._font(8))
        what = "wanted monsters" if wanted_types else "monsters"
        self._count.configure(
            text=(f"{inzone} {what} near them" if have_anchor
                  else "pick a character to follow"))
        self.window.after(200, self._draw_map)

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        on = geowalk_on.is_set() and geowalk_mode.get() == "follow"
        self._start_button.configure(text="Stop" if on else "Start",
                                     fg=th.GOLD if on else th.BUTTON_TEXT)
        who = follow_anchor_name.get()
        if who:
            self._chosen.configure(text=f"Following: {who}", fg=th.GOLD)
        self._wanted.configure(text=(f"wanted monster types: {sorted(wanted_types)}"
                                     if wanted_types else "wanted: any monster"))
        if on and geowalk_zone_radius.get():
            self._status.configure(text=f"hunting within {geowalk_zone_radius.get():.0f} units of {who or 'them'}")
        elif who:
            self._status.configure(text="set a radius, then Start")
        else:
            self._status.configure(text="pick a nearby character, set a radius, then Start")
        self._reload_list()
        self.window.after(800, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        follow_map_open.set(False)
        self.window.destroy()
        self._on_close()


class WatchWindow:
    """WATCH window: a list of players (by object id read from memory) to be
    warned about when they come near. Target a player, type their name, Add -
    the helper beeps and shows a red banner when a listed player is close."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Radar")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("watch", OVERLAY_SCALE))
        self._shown = None
        radar_open.set(True)
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._refresh()

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Radar", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Add a player two ways: target them and Add (your own "
                            "characters name themselves; for anyone else type a name), "
                            "or just type a name and Add while they're in sight - the "
                            "name is matched from memory. You're warned (beep + red "
                            "banner) when a listed player comes within the warn distance.",
                 bg=o.BG, fg=o.LABEL, font=o._font(8), wraplength=o._px(290),
                 justify="left").pack(anchor="w")
        self._tgt = tk.Label(body, text="", bg=o.BG, fg=o.DIM, font=o._font(8))
        self._tgt.pack(anchor="w", pady=(o._px(4), 0))
        addrow = tk.Frame(body, bg=o.BG)
        addrow.pack(fill="x", pady=(o._px(2), 0))
        tk.Label(addrow, text="Name", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(4)))
        self._name = tk.Entry(addrow, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                              font=o._font(9), width=13, highlightthickness=1,
                              highlightbackground=o.FIELD_BORDER)
        self._name.pack(side="left", fill="x", expand=True, padx=(0, o._px(6)))
        o._button(addrow, "Add", self._add).pack(side="left")
        drow = tk.Frame(body, bg=o.BG)
        drow.pack(fill="x", pady=(o._px(4), 0))
        tk.Label(drow, text="Warn distance", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(
            side="left", padx=(0, o._px(4)))
        self._dist = tk.Entry(drow, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                             font=o._font(9), width=7, highlightthickness=1,
                             highlightbackground=o.FIELD_BORDER)
        self._dist.insert(0, f"{(watch_warn_dist.get() or WATCH_WARN_DEFAULT):.0f}")
        self._dist.pack(side="left", padx=(0, o._px(4)))
        tk.Label(drow, text="units", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")
        self._dist.bind("<FocusOut>", lambda _ev: self._save_dist())
        self._dist.bind("<Return>", lambda _ev: self._save_dist())
        self._rows = tk.Frame(body, bg=o.FIELD, padx=o._px(8), pady=o._px(6),
                              highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        self._rows.pack(fill="x", pady=(o._px(6), 0))
        self._rows.columnconfigure(0, weight=1)
        self._near = tk.Label(body, text="", bg=o.BG, fg=o.DIM, font=o._font(8),
                              wraplength=o._px(290), justify="left")
        self._near.pack(anchor="w", pady=(o._px(4), 0))
        tk.Label(body, text="Nearby (from memory):", bg=o.BG, fg=o.LABEL,
                 font=o._font(8)).pack(anchor="w", pady=(o._px(6), 0))
        self._list = tk.Label(body, text="scanning…", bg=o.BG, fg=o.DIM, font=o._font(8),
                              wraplength=o._px(290), justify="left")
        self._list.pack(anchor="w")
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")

    def _add(self):
        th = self._o
        typed = self._name.get().strip()
        got = watch_add_target()
        if got:
            # A player is targeted: a typed name wins, else the name read from
            # that character's own client (your own characters name themselves).
            name = typed or known_character_cids.get(got[0], "")
            if not name:
                self._tgt.configure(text="unknown player - type a name", fg=th.RED); return
            watched_players[str(got[0])] = name
            _save_watched()
            self._name.delete(0, "end")
            self._shown = None
            return
        if not typed:
            self._tgt.configure(text="target a player, or type a name and Add", fg=th.RED); return
        # No target: find the typed name in memory (must be in sight). Scanning
        # takes a moment, so do it off the UI thread.
        self._tgt.configure(text=f"finding {typed}…", fg=th.DIM)

        def worker():
            cid = watch_add_name(typed)

            def done():
                if not self.window.winfo_exists():
                    return
                if not cid:
                    self._tgt.configure(text=f"{typed} not found - be in sight of them", fg=th.RED)
                else:
                    watched_players[str(cid)] = typed
                    _save_watched()
                    self._name.delete(0, "end")
                    self._shown = None
                    self._tgt.configure(text=f"added {typed}", fg=th.GREEN)
            try:
                self.window.after(0, done)
            except Exception:
                pass

        threading.Thread(target=worker, name="watch-resolve", daemon=True).start()

    def _save_dist(self):
        try:
            watch_warn_dist.set(max(0.0, float(self._dist.get())))
            _save_watched()
        except ValueError:
            self._dist.delete(0, "end")
            self._dist.insert(0, f"{(watch_warn_dist.get() or WATCH_WARN_DEFAULT):.0f}")

    def _remove(self, cid):
        watched_players.pop(cid, None)
        _save_watched()
        self._shown = None

    def _rebuild_rows(self):
        for w in self._rows.winfo_children():
            w.destroy()
        th = self._o
        if not watched_players:
            tk.Label(self._rows, text="no players watched yet", bg=th.FIELD, fg=th.DIM,
                     font=th._font(9)).grid(row=0, column=0, sticky="w")
            return
        for i, (cid, name) in enumerate(sorted(watched_players.items(), key=lambda kv: kv[1].lower())):
            tk.Label(self._rows, text=name, bg=th.FIELD, fg=th.TEXT, font=th._font(9),
                     anchor="w", width=18).grid(row=i, column=0, sticky="we")
            th._button(self._rows, "Remove", lambda c=cid: self._remove(c)).grid(
                row=i, column=1, pady=th._px(2))

    def _refresh(self):
        if not self.window.winfo_exists():
            return
        th = self._o
        got = watch_add_target()
        if got:
            known = known_character_cids.get(got[0])
            label = (f"targeted {known}  ({got[1]:.0f}u away)" if known
                     else f"targeted player id {got[0]}  ({got[1]:.0f}u away)")
            self._tgt.configure(text=label, fg=th.TEXT)
        else:
            self._tgt.configure(text="no player targeted", fg=th.DIM)
        key = tuple(sorted(watched_players.items()))
        if key != self._shown:
            self._shown = key
            self._rebuild_rows()
        near = nearby_watched.get()
        if near:
            self._near.configure(text="NEAR NOW: " + ", ".join(f"{n} {d:.0f}u" for n, d in near), fg=th.RED)
        else:
            self._near.configure(text="none near", fg=th.DIM)
        named = nearby_named_list.get()
        if named is None:
            self._list.configure(text="scanning…", fg=th.DIM)
        elif not named:
            self._list.configure(text="nothing named nearby", fg=th.DIM)
        else:
            shown = named[:12]
            text = ", ".join(
                f"{nm}{' (you)' if cid in known_character_cids else ''} {d:.0f}u"
                for d, nm, _isp, cid in shown)
            if len(named) > len(shown):
                text += f",  +{len(named) - len(shown)} more"
            self._list.configure(text=text, fg=th.TEXT)
        self.window.after(500, self._refresh)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        radar_open.set(False)
        self.window.destroy()
        self._on_close()


class SpamEditor:
    """SPAMEDIT window: the SPAM_SLOTS keys SPAM presses in order (one
    character, or F1-F12; empty = skipped) and the time between presses.
    Changes are used and saved to SPAM_SETTINGS_PATH as you type; a field
    turns red while it holds something that can't be used."""

    def __init__(self, overlay, on_close):
        o = self._o = overlay
        self._on_close = on_close
        spam_editor_open.set()  # SPAM pauses while you type here

        top = self.window = tk.Toplevel(o.root)
        top.title("Spam")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("spam", OVERLAY_SCALE))
        self._build()
        self._grip = ResizeGrip(top, self._o, lambda: self._o.scale, self._rescale,
                                "spam", OVERLAY_SCALE_RANGE, step=0.05, proportional=True)

        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        top.after(50, lambda: (top.focus_force(), self._focus(0)))
        self._refresh_toggle()

    def _refresh_toggle(self):
        if not self.window.winfo_exists():
            return
        try:
            if spam_on.is_set():
                self._toggle.configure(text="■  Stop spam", fg=self._o.RED)
            else:
                self._toggle.configure(text="Start spam", fg=self._o.TEXT)
        except tk.TclError:
            return
        self.window.after(300, self._refresh_toggle)

    def _rescale(self, scale):
        self._o.scale = scale
        for child in self.window.winfo_children():
            if child is not self._grip.widget:
                child.destroy()
        self._build()
        self._grip.restyle(self._o)

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Spam", self.close)

        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        # Start/Stop the spamming right here - Spam and SpamEdit are one window.
        self._toggle = o._button(body, "Start spam", spam, primary=True)
        self._toggle.pack(fill="x", pady=(0, o._px(8)))
        tk.Label(body, text="Keys, pressed in this order", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w")
        grid = tk.Frame(body, bg=o.BG)
        grid.pack(anchor="w", pady=(o._px(2), o._px(8)))
        settings = spam_settings.get()
        self._entries = []
        self._key_vars = []
        per_row = 5
        for i, key in enumerate(settings["keys"]):
            cell = tk.Frame(grid, bg=o.BG)
            cell.grid(row=i // per_row, column=i % per_row, padx=(0, o._px(4)), pady=o._px(2))
            tk.Label(cell, text=str(i + 1), bg=o.BG, fg=o.DIM, font=o._font(8)).pack()
            var = tk.StringVar(value=key)
            entry = self._entry(cell, var, width=4)
            entry.pack(ipady=o._px(3))
            var.trace_add("write", lambda *_a: self._changed())
            entry.bind("<Return>", lambda _e, n=i: self._focus(n + 1))
            self._key_vars.append(var)
            self._entries.append(entry)

        tk.Label(body, text="Time between keys (ms)", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w")
        speed = tk.Frame(body, bg=o.BG)
        speed.pack(fill="x", pady=(o._px(2), 0))
        self._interval_var = tk.StringVar(value=str(settings["interval_ms"]))
        self._interval_entry = self._entry(speed, self._interval_var, width=7)
        self._interval_entry.pack(side="left", ipady=o._px(3))
        self._interval_var.trace_add("write", lambda *_a: self._changed())
        self._rate = tk.Label(speed, text="", bg=o.BG, fg=o.GOLD, font=o._font(9))
        self._rate.pack(side="left", padx=(o._px(8), 0))

        # Keys for each other game while it's minimized (Spam must be on).
        tk.Label(body, text="Other windows (while Spam is on)", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w", pady=(o._px(10), 0))
        panel = tk.Frame(body, bg=o.FIELD, padx=o._px(8), pady=o._px(6),
                         highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        panel.pack(fill="x", pady=(o._px(2), 0))
        panel.columnconfigure(2, weight=1)
        self._window_rows = []  # [(character name, on var, keys var, entry)]
        saved = settings.get("windows", {})
        names = [character_names.get(h) for h in game_windows()]
        for n, name in enumerate(names):
            entry_saved = saved.get(name or "", {"on": False, "keys": "1234567890"})
            on = tk.BooleanVar(value=entry_saved["on"])
            check = tk.Checkbutton(panel, variable=on, bg=o.FIELD, activebackground=o.FIELD,
                                   selectcolor=o.BG, fg=o.TEXT, bd=0, highlightthickness=0,
                                   command=self._changed, state="normal" if name else "disabled")
            check.grid(row=n, column=0, sticky="w")
            tk.Label(panel, text=name or f"Game {n + 1} (name not read yet)", bg=o.FIELD,
                     fg=o.TEXT if name else o.DIM, font=o._font(9), anchor="w").grid(
                row=n, column=1, sticky="w", padx=(0, o._px(8)))
            keys_var = tk.StringVar(value=entry_saved["keys"])
            entry = self._entry(panel, keys_var, width=14)
            entry.configure(justify="left", state="normal" if name else "disabled")
            entry.grid(row=n, column=2, sticky="ew", pady=o._px(2), ipady=o._px(2))
            keys_var.trace_add("write", lambda *_a: self._changed())
            if name:
                self._window_rows.append((name, on, keys_var, entry))
        if not names:
            tk.Label(panel, text="No Lineage II windows open", bg=o.FIELD, fg=o.DIM,
                     font=o._font(9)).grid(row=0, column=0, columnspan=3, sticky="w")
        tk.Label(body, text="Tick a character and type its keys, e.g. 1234567890 or 1 2 F1. "
                            "They're pressed in that game while Spam is on - in the background, minimized or in front. "
                            "Names are read from each game, so they show without switching to it.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(3), 0))

        tk.Label(top, text=f"1 character or F1-F12  •  {SPAM_MIN_INTERVAL_MS}-"
                           f"{SPAM_MAX_INTERVAL_MS} ms  •  saves automatically",
                 bg=o.BG, fg=o.DIM, font=o._font(8)).pack(padx=o._px(12))
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")
        self._changed()

    def _entry(self, parent, var, width):
        o = self._o
        return tk.Entry(parent, textvariable=var, bg=o.FIELD, fg=o.TEXT, justify="center",
                        insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                        highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                        font=o._font(10), width=width)

    def _focus(self, index):
        entry = self._entries[index % len(self._entries)]
        entry.focus_set()
        entry.select_range(0, "end")

    def _changed(self):
        o = self._o
        keys = []
        for var, entry in zip(self._key_vars, self._entries):
            key = var.get().strip()
            ok = key == "" or spam_key_vk(key) is not None
            entry.configure(fg=o.TEXT if ok else o.RED)
            keys.append(key.upper() if ok and len(key) > 1 else key if ok else "")
        try:
            interval = int(self._interval_var.get().strip())
            ok = SPAM_MIN_INTERVAL_MS <= interval <= SPAM_MAX_INTERVAL_MS
        except ValueError:
            interval, ok = None, False
        self._interval_entry.configure(fg=o.TEXT if ok else o.RED)
        if not ok:
            interval = spam_settings.get()["interval_ms"]
        self._rate.configure(text=f"= {1000 / interval:.4g} keys a second")
        # Characters not open now keep what was saved for them.
        windows = dict(spam_settings.get().get("windows", {}))
        for name, on, keys_var, entry in getattr(self, "_window_rows", []):
            vks, ok = parse_key_list(keys_var.get())
            entry.configure(fg=o.TEXT if ok else o.RED)
            windows[name] = {"on": bool(on.get()), "keys": keys_var.get().strip()}
        settings = {"keys": keys, "interval_ms": interval, "windows": windows}
        if settings != spam_settings.get():
            spam_settings.set(settings)
            try:
                save_spam_settings(settings)
            except OSError as e:
                print(f"SPAMEDIT: could not save the settings: {e}")

    def lift(self):
        self.window.lift()
        self.window.focus_force()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        settings = spam_settings.get()
        print(f"SPAMEDIT: keys {' '.join(k for k in settings['keys'] if k) or 'none'}, "
              f"every {settings['interval_ms']} ms.")
        spam_editor_open.clear()
        self.window.destroy()
        self._on_close()


class MirrorEditor:
    """MIRROREDIT window: which keys MIRROR copies and which characters get
    them. Changes are used and saved to MIRROR_SETTINGS_PATH as you make them;
    the keys field turns red while it holds something that can't be used."""

    def __init__(self, overlay, on_close):
        self._on_close = on_close
        mirror_editor_open.set()  # MIRROR pauses while you type here

        top = self.window = tk.Toplevel(overlay.root)
        top.title("Dualplay")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=overlay.BG, highlightthickness=1,
                      highlightbackground=overlay.BORDER, highlightcolor=overlay.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("mirror", OVERLAY_SCALE))
        self._build()
        self._grip = ResizeGrip(top, self._o, lambda: self._o.scale, self._rescale,
                                "mirror", OVERLAY_SCALE_RANGE, step=0.05, proportional=True)

        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        top.after(50, top.focus_force)
        self._refresh_toggle()

    def _refresh_toggle(self):
        if not self.window.winfo_exists():
            return
        try:
            if mirror_on.is_set():
                self._toggle.configure(text="■  Stop dualplay", fg=self._o.RED)
            else:
                self._toggle.configure(text="Start dualplay", fg=self._o.TEXT)
        except tk.TclError:
            return
        self.window.after(300, self._refresh_toggle)

    def _rescale(self, scale):
        self._o.scale = scale
        for child in self.window.winfo_children():
            if child is not self._grip.widget:
                child.destroy()
        self._build()
        self._grip.restyle(self._o)

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Dualplay", self.close)
        settings = mirror_settings.get()

        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        # Start/Stop dualplay here - Mirror and MirrorEdit are one window now.
        self._toggle = o._button(body, "Start dualplay", self.toggle, primary=True)
        self._toggle.pack(fill="x", pady=(0, o._px(8)))
        tk.Label(body, text="Keys to copy", bg=o.BG, fg=o.LABEL, font=o._font(9)).pack(anchor="w")
        self._keys_var = tk.StringVar(value=settings["keys"])
        self._keys_entry = tk.Entry(body, textvariable=self._keys_var, bg=o.FIELD, fg=o.TEXT,
                                    insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                                    highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                                    font=o._font(10), width=34)
        self._keys_entry.pack(fill="x", pady=(o._px(2), 0), ipady=o._px(3))
        self._keys_var.trace_add("write", lambda *_a: self._changed())
        tk.Label(body, text="e.g. 1234567890 or 1 2 F1. Digits and letters are also copied "
                            "while you type in chat, so leave out what you chat with.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(3), 0))

        tk.Label(body, text="Characters that copy them", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w", pady=(o._px(10), 0))
        panel = tk.Frame(body, bg=o.FIELD, padx=o._px(8), pady=o._px(6),
                         highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        panel.pack(fill="x", pady=(o._px(2), 0))
        panel.columnconfigure(1, weight=1)
        for column, heading in ((0, "Copy"), (1, "Character"), (2, "Keys it skips"), (3, "Healer")):
            tk.Label(panel, text=heading, bg=o.FIELD, fg=o.DIM, font=o._font(8)).grid(
                row=0, column=column, sticky="w", padx=(0, o._px(8)))
        self._healer_var = tk.StringVar(value=settings["healer"])
        self._window_rows = []  # [(character name, on var, skip var, skip entry)]
        names = [character_names.get(h) for h in game_windows()]
        for n, name in enumerate(names, 1):
            saved = settings["windows"].get(name or "", {"on": False, "skip": ""})
            state = "normal" if name else "disabled"
            on = tk.BooleanVar(value=saved["on"])
            tk.Checkbutton(panel, variable=on, bg=o.FIELD, activebackground=o.FIELD,
                           selectcolor=o.BG, fg=o.TEXT, bd=0, highlightthickness=0,
                           command=self._changed, state=state).grid(row=n, column=0, sticky="w")
            tk.Label(panel, text=name or f"Game {n} (name not read yet)", bg=o.FIELD,
                     fg=o.TEXT if name else o.DIM, font=o._font(9), anchor="w").grid(
                row=n, column=1, sticky="w", padx=(0, o._px(8)))
            skip = tk.StringVar(value=saved["skip"])
            entry = self._entry(body=panel, var=skip, width=8)
            entry.configure(state=state)
            entry.grid(row=n, column=2, sticky="w", padx=(0, o._px(8)), pady=o._px(1), ipady=o._px(2))
            skip.trace_add("write", lambda *_a: self._changed())
            tk.Radiobutton(panel, variable=self._healer_var, value=name or f"?{n}", bg=o.FIELD,
                           activebackground=o.FIELD, selectcolor=o.BG, fg=o.TEXT, bd=0,
                           highlightthickness=0, command=self._changed, state=state).grid(
                row=n, column=3, sticky="w")
            if name:
                self._window_rows.append((name, on, skip, entry))
        if not names:
            tk.Label(panel, text="No Lineage II windows open", bg=o.FIELD, fg=o.DIM,
                     font=o._font(9)).grid(row=1, column=0, columnspan=4, sticky="w")
        tk.Radiobutton(panel, text="No healer", variable=self._healer_var, value="", bg=o.FIELD,
                       activebackground=o.FIELD, selectcolor=o.BG, fg=o.DIM, bd=0, highlightthickness=0,
                       font=o._font(8), command=self._changed).grid(
            row=len(names) + 2, column=2, columnspan=2, sticky="e")
        tk.Label(body, text="The game you start Dualplay in is the main one: only keys pressed "
                            "there are copied, and never back to itself. Names are read from "
                            "each game, so they show without switching to it.",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(3), 0))

        tk.Label(body, text="Resurrecting the party", bg=o.BG, fg=o.LABEL,
                 font=o._font(9)).pack(anchor="w", pady=(o._px(10), 0))
        ress = tk.Frame(body, bg=o.BG)
        ress.pack(fill="x", pady=(o._px(2), 0))
        tk.Label(ress, text="Healer's resurrect key", bg=o.BG, fg=o.TEXT,
                 font=o._font(9)).pack(side="left", padx=(0, o._px(8)))
        self._ress_var = tk.StringVar(value=settings["ress_key"])
        self._ress_entry = self._entry(body=ress, var=self._ress_var, width=6)
        self._ress_entry.pack(side="left", ipady=o._px(3))
        self._ress_var.trace_add("write", lambda *_a: self._changed())
        o._button(ress, "Test /target", self._test_target).pack(side="right")
        order = party_positions(game_hwnd())
        tk.Label(body, text="Party window order, from CP: "
                            + (", ".join(f"{i}. {n}" for i, n in enumerate(order, 1)) or "no names saved"),
                 bg=o.BG, fg=o.GOLD, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w", pady=(o._px(4), 0))
        self._test_note = tk.Label(body, text="While Dualplay is on, keep the main game in front. When someone's "
                                              "name goes grey, the healer types /target and presses this key.",
                                   bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(300), justify="left")
        self._test_note.pack(anchor="w", pady=(o._px(3), 0))

        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(4), o._px(10)))
        o._button(buttons, "Done", self.close).pack(fill="x")
        self._changed()

    def _entry(self, body, var, width):
        o = self._o
        return tk.Entry(body, textvariable=var, bg=o.FIELD, fg=o.TEXT, justify="center",
                        insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                        highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                        font=o._font(10), width=width, disabledbackground=o.FIELD)

    def _test_target(self):
        """Makes the healer target the first name of the list, nothing more:
        the only way to see that its game takes typing in the background."""
        healer = mirror_settings.get()["healer"]
        hwnd = healer_window(healer) if healer else None
        names = party_positions(game_hwnd())
        if not hwnd or not names:
            self._test_note.configure(text="Choose a healer that's open, and save names with Edit CP, first.",
                                      fg=self._o.RED)
            return
        threading.Thread(target=healer_target, args=(hwnd, names[0]), name="mirror-test",
                         daemon=True).start()
        print(f"MIRROREDIT: test - {healer}: /target {names[0]}.")
        self._test_note.configure(text=f"Sent to {healer}: /target {names[0]}. Look at its game: "
                                       "is that the target now?", fg=self._o.GOLD)

    def _changed(self):
        o = self._o
        current = mirror_settings.get()
        text = self._keys_var.get().strip()
        vks, ok = parse_key_list(text)
        ok = ok and bool(vks)
        self._keys_entry.configure(fg=o.TEXT if ok else o.RED)
        # Characters not open now keep what was saved for them.
        windows = dict(current["windows"])
        for name, on, skip, entry in self._window_rows:
            entry.configure(fg=o.TEXT if parse_key_list(skip.get())[1] else o.RED)
            windows[name] = {"on": bool(on.get()), "skip": skip.get().strip()}
        ress_key = current["ress_key"]
        ress_text = self._ress_var.get().strip()
        ress_ok = ress_text == "" or spam_key_vk(ress_text) is not None
        self._ress_entry.configure(fg=o.TEXT if ress_ok else o.RED)
        if ress_ok:
            ress_key = ress_text.upper() if len(ress_text) > 1 else ress_text
        settings = {"keys": text if ok else current["keys"], "windows": windows,
                    "healer": self._healer_var.get(), "ress_key": ress_key}
        if settings != current:
            mirror_settings.set(settings)
            try:
                save_mirror_settings(settings)
            except OSError as e:
                print(f"MIRROREDIT: could not save the settings: {e}")

    def toggle(self):
        """Start/Stop dualplay from inside the window (same as the old Mirror
        button): turn it off, or on once someone is ticked to copy to."""
        if not mirror_on.is_set() and not mirror_followers(game_hwnd()):
            print("DUALPLAY: tick a character below to copy to first.")
            return
        mirror()

    def lift(self):
        self.window.lift()
        self.window.focus_force()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        settings = mirror_settings.get()
        ticked = [name for name, w in settings["windows"].items() if w["on"]]
        print(f"MIRROREDIT: keys {settings['keys']}, to {', '.join(ticked) or 'nobody'}; "
              f"healer {settings['healer'] or 'none'}, resurrect key {settings['ress_key'] or 'none'}.")
        mirror_editor_open.clear()
        self.window.destroy()
        self._on_close()


# --- License ------------------------------------------------------------------
# A key is 12 bytes in base32 (20 letters/digits, shown in groups of 5):
# 2 bytes = expiry (days after LICENSE_EPOCH), 10 bytes = signature of
# "MACHINE-ID|expiry" with LICENSE_SECRET. So a key only works on the PC it
# was made for, and its expiry can't be changed without breaking it.

license_expiry = LatestValue()  # datetime.date the current license runs out


def machine_id():
    """This PC's ID for licensing, e.g. '3F2A-91C0-7B4D' (from Windows'
    MachineGuid, hashed - stays the same across restarts and reinstalls of
    this program)."""
    try:
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography",
                            0, winreg.KEY_READ | winreg.KEY_WOW64_64KEY) as key:
            guid = winreg.QueryValueEx(key, "MachineGuid")[0]
    except OSError:
        guid = os.environ.get("COMPUTERNAME", "unknown")
    digest = hashlib.sha256(f"l2helper:{guid}".encode()).hexdigest()[:12].upper()
    return "-".join(digest[i:i + 4] for i in range(0, 12, 4))


def _license_signature(mid, expiry_days):
    return hmac.new(LICENSE_SECRET, f"{mid}|{expiry_days}".encode(), hashlib.sha256).digest()[:10]


def license_expiry_date(key, mid):
    """The expiry date in `key` if it's a genuine key for machine `mid`,
    else None (wrong PC, typo, or made up)."""
    letters = re.sub(r"[^A-Z2-7]", "", key.upper())
    try:
        data = base64.b32decode(letters + "=" * (-len(letters) % 8))
    except ValueError:
        return None
    if len(data) != 12 or base64.b32encode(data).decode().rstrip("=") != letters:
        return None  # wrong length, or spare bits in the last letter changed
    days = int.from_bytes(data[:2], "big")
    if not hmac.compare_digest(data[2:], _license_signature(mid, days)):
        return None
    return LICENSE_EPOCH + datetime.timedelta(days=days)


def _read_license_file():
    """(key, last date the program was used) from LICENSE_PATH, or (None, None)."""
    try:
        with open(LICENSE_PATH, encoding="utf-8") as f:
            parts = f.read().split()
    except OSError:
        return None, None
    key = parts[0] if parts else None
    try:
        last_seen = datetime.date.fromisoformat(parts[1]) if len(parts) > 1 else None
    except ValueError:
        last_seen = None
    return key, last_seen


def _write_license_file(key, last_seen):
    try:
        with open(LICENSE_PATH, "w", encoding="utf-8") as f:
            f.write(f"{key}\n{last_seen.isoformat()}\n")
    except OSError as e:
        print(f"LICENSE: could not save {LICENSE_PATH}: {e}")


def check_license(key=None):
    """Check `key` (or the saved one). Returns (expiry date or None, message).
    A good key is saved with today's date; using the program with the clock
    turned back more than a day before that is refused."""
    saved_key, last_seen = _read_license_file()
    key = key or saved_key
    if not key:
        return None, "Enter your license key."
    expiry = license_expiry_date(key, machine_id())
    if not expiry:
        return None, "That key isn't valid for this PC. Check it, or ask for a new one."
    today = datetime.date.today()
    if last_seen and today < last_seen - datetime.timedelta(days=1):
        return None, "Your PC's date looks wrong (earlier than your last use). Fix the clock."
    if today > expiry:
        return None, f"Your license expired on {expiry:%d %b %Y}. Enter a new key."
    _write_license_file(key.strip().upper(), max(today, last_seen or today))
    license_expiry.set(expiry)
    return expiry, f"Licensed until {expiry:%d %b %Y}."


class ScanWindow:
    """SCAN SHOPS window: optional item to look for, Scan / Stop buttons, the
    scan's status, and every item read (gold = matches the search; the mark
    is ✓ when the price digits confirmed the words, ~ when only the words
    were readable). Results are also saved to SCAN_RESULTS_PATH."""

    def __init__(self, overlay, on_close):
        self._on_close = on_close
        self._shown = -1
        o = self._o = overlay

        top = self.window = tk.Toplevel(o.root)
        top.title("Scan Shops")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)

        o._header(top, "Scan shops", self.close)

        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="both", expand=True)
        tk.Label(body, text="Look for item (optional)", bg=o.BG, fg=o.DIM,
                 font=o._font(8)).pack(anchor="w")
        self._search = tk.StringVar()
        entry = tk.Entry(body, textvariable=self._search, bg=o.FIELD, fg=o.TEXT,
                         insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                         highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                         font=o._font(10), width=34)
        entry.pack(fill="x", ipady=o._px(3), pady=(o._px(2), o._px(6)))
        # SPAM and walking stay off while you type here.
        entry.bind("<FocusIn>", lambda _e: scan_window_open.set())
        entry.bind("<FocusOut>", lambda _e: scan_window_open.clear())
        entry.bind("<Return>", lambda _e: self.scan())

        buttons = tk.Frame(body, bg=o.BG)
        buttons.pack(fill="x")
        gap = o._px(6)
        self._scan_button = o._button(buttons, "▶  Scan", self.scan, primary=True)
        self._scan_button.pack(side="left", fill="x", expand=True, padx=(0, gap))
        o._button(buttons, "■  Stop", scan_stop.set).pack(side="left", fill="x", expand=True)

        self._status = tk.Label(body, text="Only Sell shops are opened. It never buys.",
                                bg=o.BG, fg=o.DIM, font=o._font(8), anchor="w",
                                justify="left", wraplength=o._px(300))
        self._status.pack(fill="x", pady=(o._px(6), o._px(4)))
        self._list = tk.Listbox(body, bg=o.FIELD, fg=o.TEXT, relief="flat",
                                highlightthickness=1, highlightbackground=o.BUTTON_BORDER,
                                selectbackground=o.BUTTON_HOVER, font=o._font(9),
                                width=42, height=10, activestyle="none")
        self._list.pack(fill="both", expand=True)
        tk.Label(body, text=f"Saved to {os.path.basename(SCAN_RESULTS_PATH)}  •  "
                            "move the mouse to stop a scan",
                 bg=o.BG, fg=o.DIM, font=o._font(8)).pack(anchor="w", pady=(o._px(4), 0))

        # Bottom left, over the chat: store windows open in the middle of the
        # screen, and the scan must be able to click them.
        top.update_idletasks()
        _, screen_h = screen_size()
        top.geometry(f"+10+{max(0, screen_h - top.winfo_reqheight() - 70)}")
        top.after(50, lambda: (top.focus_force(), entry.focus_set()))
        self._poll()

    def scan(self):
        self.window.focus_set()  # leave the search box so SPAM etc. work again
        scan_window_open.clear()
        start_scan(self._search.get().strip())

    def _poll(self):
        o = self._o
        running = scan_running.is_set()
        self._scan_button.configure(text="Scanning…" if running else "▶  Scan",
                                    fg=o.DIM if running else o.TEXT)
        status = scan_status.get()
        if status:
            self._status.configure(text=status,
                                   fg=o.GOLD if status.startswith("FOUND") else o.TEXT)
        results = scan_results()
        if len(results) != self._shown:
            self._list.delete(0, "end")
            for item in results:
                mark = "✓" if item["verified"] else "~"
                self._list.insert("end", f"{mark} {item['owner']}: {item['name']} "
                                         f"×{item['qty']:,}  @ {item['unit']:,}")
                if item["match"]:
                    self._list.itemconfigure("end", fg=o.GOLD)
            self._list.see("end")
            self._shown = len(results)
        self._after = self.window.after(300, self._poll)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        scan_stop.set()
        scan_window_open.clear()
        self.window.after_cancel(self._after)
        self.window.destroy()
        self._on_close()


class TradingPostWindow:
    """WORLD TRADING POST window: up to five items to watch, each with a min
    and max Gold Coin price and how many to buy, plus a refresh interval and a
    total-spend cap. Start brings the active game to the front, searches the
    open World Trading Post for each item, and buys matches within range,
    re-checking the item and price on the confirm dialog before clicking OK.
    Buys are saved to WTP_BUYS_PATH."""

    def __init__(self, overlay, on_close):
        self._on_close = on_close
        self._shown = -1
        o = self._o = overlay

        top = self.window = tk.Toplevel(o.root)
        top.title("World Trading Post")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        o._header(top, "Trading post", self.close)

        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="both", expand=True)
        tk.Label(body, text="Buy these items when they're listed in range (unit = total ÷ qty):",
                 bg=o.BG, fg=o.DIM, font=o._font(8), anchor="w").pack(fill="x")

        def entry(parent, width):
            e = tk.Entry(parent, bg=o.FIELD, fg=o.TEXT, insertbackground=o.GOLD,
                         relief="flat", highlightthickness=1, highlightbackground=o.BUTTON_BORDER,
                         highlightcolor=o.GOLD, font=o._font(9), width=width)
            e.bind("<FocusIn>", lambda _e: wtp_window_open.set())
            e.bind("<FocusOut>", lambda _e: wtp_window_open.clear())
            return e

        tk.Label(body, text="Tab = the category tab the item is under (Misc, Equip, …).",
                 bg=o.BG, fg=o.DIM, font=o._font(8), anchor="w").pack(fill="x")

        grid = tk.Frame(body, bg=o.BG)
        grid.pack(fill="x", pady=(o._px(4), o._px(2)))
        for col, text in enumerate(("Tab", "Item name", "Min", "Max", "Qty")):
            tk.Label(grid, text=text, bg=o.BG, fg=o.DIM, font=o._font(8),
                     anchor="w").grid(row=0, column=col, sticky="w", padx=(0, o._px(4)))

        cfg = wtp_cfg.get() or {}
        targets = cfg.get("targets") or []
        self._rows = []
        for i in range(WTP_SLOTS):
            t = targets[i] if i < len(targets) else {}
            tab, name = entry(grid, 8), entry(grid, 16)
            mn, mx, qty = entry(grid, 5), entry(grid, 5), entry(grid, 4)
            tab.grid(row=i + 1, column=0, padx=(0, o._px(4)), pady=o._px(1))
            name.grid(row=i + 1, column=1, padx=(0, o._px(4)))
            mn.grid(row=i + 1, column=2, padx=(0, o._px(4)))
            mx.grid(row=i + 1, column=3, padx=(0, o._px(4)))
            qty.grid(row=i + 1, column=4)
            tab.insert(0, t.get("category", ""))
            name.insert(0, t.get("name", ""))
            mn.insert(0, str(t.get("min", 0) or 0))
            mx.insert(0, str(t.get("max", 0) or 0))
            qty.insert(0, str(t.get("max_qty", 1) or 1))
            self._rows.append((tab, name, mn, mx, qty))

        opts = tk.Frame(body, bg=o.BG)
        opts.pack(fill="x", pady=(o._px(6), o._px(2)))
        tk.Label(opts, text="Refresh every", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")
        self._interval = entry(opts, 5)
        self._interval.pack(side="left", padx=o._px(4))
        self._interval.insert(0, str(int(cfg.get("interval", WTP_DEFAULT_INTERVAL) or WTP_DEFAULT_INTERVAL)))
        tk.Label(opts, text="s    Spend cap", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")
        self._cap = entry(opts, 8)
        self._cap.pack(side="left", padx=o._px(4))
        self._cap.insert(0, str(cfg.get("cap", 0) or 0))
        tk.Label(opts, text="(0 = none)", bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left")

        self._scout = tk.BooleanVar(value=bool(cfg.get("scout", False)))
        scout = tk.Checkbutton(body, text="Scout mode: scan every tab (scroll each list), ignore Search",
                               variable=self._scout, bg=o.BG, fg=o.TEXT, selectcolor=o.FIELD,
                               activebackground=o.BG, activeforeground=o.TEXT, font=o._font(8),
                               anchor="w", highlightthickness=0, bd=0)
        scout.pack(fill="x", pady=(o._px(2), 0))

        buttons = tk.Frame(body, bg=o.BG)
        buttons.pack(fill="x", pady=(o._px(6), o._px(2)))
        gap = o._px(6)
        self._start_button = o._button(buttons, "▶  Start", self._start, primary=True)
        self._start_button.pack(side="left", fill="x", expand=True, padx=(0, gap))
        o._button(buttons, "■  Stop", self._stop, dim=True).pack(side="left", fill="x", expand=True)

        self._status = tk.Label(body, text="Open the World Trading Post on the game, then Start.",
                                bg=o.BG, fg=o.DIM, font=o._font(8), anchor="w", justify="left",
                                wraplength=o._px(330))
        self._status.pack(fill="x", pady=(o._px(6), o._px(4)))
        self._list = tk.Listbox(body, bg=o.FIELD, fg=o.TEXT, relief="flat",
                                highlightthickness=1, highlightbackground=o.BUTTON_BORDER,
                                selectbackground=o.BUTTON_HOVER, font=o._font(9),
                                width=46, height=9, activestyle="none")
        self._list.pack(fill="both", expand=True)
        tk.Label(body, text=f"Buys saved to {os.path.basename(WTP_BUYS_PATH)}  •  "
                            "move the mouse to pause",
                 bg=o.BG, fg=o.DIM, font=o._font(8)).pack(anchor="w", pady=(o._px(4), 0))

        top.update_idletasks()
        _, screen_h = screen_size()
        top.geometry(f"+10+{max(0, screen_h - top.winfo_reqheight() - 70)}")
        self._poll()

    def _read_targets(self):
        def num(text, default=0):
            digits = re.sub(r"[^\d]", "", text or "")
            return int(digits) if digits else default
        targets = [{"category": tab.get().strip(), "name": name.get().strip(),
                    "min": num(mn.get()), "max": num(mx.get()), "max_qty": max(1, num(qty.get(), 1))}
                   for tab, name, mn, mx, qty in self._rows]
        interval = max(4, num(self._interval.get(), int(WTP_DEFAULT_INTERVAL)))
        return targets, interval, num(self._cap.get()), bool(self._scout.get())

    def _start(self):
        targets, interval, cap, scout = self._read_targets()
        save_wtp_cfg(targets, interval, cap, scout)
        if not any(t["name"] for t in targets):
            wtp_status.set("Add at least one item name first")
            return
        self.window.focus_set()
        wtp_window_open.clear()
        _wtp_reset_run()
        _wtp_record("sniper started")
        wtp_on.set()

    def _stop(self):
        wtp_on.clear()
        wtp_status.set("Stopped.")

    def _poll(self):
        o = self._o
        running = wtp_on.is_set()
        self._start_button.configure(text="Watching…" if running else "▶  Start",
                                     fg=o.DIM if running else o.TEXT)
        status = wtp_status.get()
        if status:
            self._status.configure(text=status,
                                   fg=o.GOLD if status.startswith(("BOUGHT", "Short")) else o.TEXT)
        lines = wtp_log_lines()
        if len(lines) != self._shown:
            self._list.delete(0, "end")
            for ln in lines:
                self._list.insert("end", ln)
                if "BOUGHT" in ln:
                    self._list.itemconfigure("end", fg=o.GOLD)
            self._list.see("end")
            self._shown = len(lines)
        self._after = self.window.after(300, self._poll)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        wtp_window_open.clear()
        self.window.after_cancel(self._after)
        self.window.destroy()
        self._on_close()


class TargetGearWindow:
    """TARGET GEAR window: on demand, show what the character you currently have
    TARGETED has equipped. Reads only when you press Read, and only that target.
    For other players it can show only their visible (drawn) gear - weapon,
    armour, cloak, circlet, boots - never their jewels, artifacts or bag, and
    what shows is the appearance (a new class's look or a costume can differ
    from the real item)."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Target gear")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("zone", OVERLAY_SCALE))
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Target gear", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text="Target a character in-game, then press Read to see what they have equipped.",
                 bg=o.BG, fg=o.LABEL, font=o._font(9), wraplength=o._px(260),
                 justify="left").pack(anchor="w")
        o._button(body, "Read target", self._read).pack(anchor="w", pady=(o._px(6), o._px(4)))
        self._list = tk.Listbox(body, height=8, bg=o.FIELD, fg=o.TEXT, font=o._font(9),
                                relief="flat", highlightthickness=1, selectmode="browse",
                                highlightbackground=o.FIELD_BORDER, selectbackground=o.GOLD,
                                selectforeground=o.BG, activestyle="none", exportselection=False)
        self._list.pack(fill="x")
        self._note = tk.Label(body, text="Visible gear only - jewels, artifacts and bags aren't readable for other players.",
                              bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(260),
                              justify="left")
        self._note.pack(anchor="w", pady=(o._px(4), 0))

    def _read(self):
        self._note.configure(text="Reading…", fg=self._o.TEXT)
        threading.Thread(target=self._do_read, daemon=True).start()

    def _do_read(self):
        try:
            lines = read_target_gear()
        except Exception as e:
            lines = [f"error: {e}"]
        try:
            self.window.after(0, lambda: self._show(lines))
        except Exception:
            pass

    def _show(self, lines):
        if not self.window.winfo_exists():
            return
        self._list.delete(0, "end")
        for ln in lines:
            self._list.insert("end", ln)
        self._note.configure(
            text="Visible gear only - jewels, artifacts and bags aren't readable for other players.",
            fg=self._o.DIM)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        self.window.destroy()
        self._on_close()


class AutopilotWindow:
    """AUTOPILOT window: keep the game you're on farming by itself, in the
    background. Save the farm spot, set the keys, Start. The window is only
    the control panel - closing it leaves the autopilot running; Stop stops
    it. What it does is in the AUTOPILOT notes above autopilot_loop."""

    def __init__(self, overlay, on_close):
        self._overlay = overlay
        self._on_close = on_close
        o = overlay
        top = self.window = tk.Toplevel(o.root)
        top.title("Autopilot")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=o.BG, highlightthickness=1,
                      highlightbackground=o.BORDER, highlightcolor=o.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("zone", OVERLAY_SCALE))
        self._cfg = load_autopilot_cfg()
        self._shown = None
        self._build()
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._after = top.after(300, self._poll)

    def _entry(self, parent, value, width=6):
        o = self._o
        e = tk.Entry(parent, bg=o.FIELD, fg=o.TEXT, insertbackground=o.TEXT, relief="flat",
                     font=o._font(9), width=width, justify="center", highlightthickness=1,
                     highlightbackground=o.FIELD_BORDER)
        e.insert(0, str(value))
        e.pack(side="left")
        return e

    def _row(self, parent, label):
        o = self._o
        row = tk.Frame(parent, bg=o.BG)
        row.pack(fill="x", pady=(o._px(3), 0))
        tk.Label(row, text=label, bg=o.BG, fg=o.LABEL, font=o._font(9), width=18,
                 anchor="w").pack(side="left")
        return row

    def _hint(self, row, text):
        o = self._o
        tk.Label(row, text=text, bg=o.BG, fg=o.DIM, font=o._font(8)).pack(side="left", padx=(o._px(4), 0))

    def _spot_text(self):
        s = self._cfg.get("spot")
        return "not saved yet" if not s else f"({s['x']:.0f}, {s['y']:.0f}, {(s.get('z') or 0):.0f})"

    def _build(self):
        o, top, cfg = self._o, self.window, self._cfg
        o._header(top, "Autopilot", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        tk.Label(body, text=("Keeps the game farming by itself, in the background: the game's Auto Hunt "
                             "fights and the walker keeps it near your spot. After a death it waits for a "
                             "resurrection (e.g. your healer with Party Ress), accepts it and starts Auto "
                             "Hunt again. Keep the game window open (it can be behind other windows)."),
                 bg=o.BG, fg=o.LABEL, font=o._font(8), wraplength=o._px(300),
                 justify="left").pack(anchor="w")
        row = self._row(body, "Farm spot")
        self._spot_label = tk.Label(row, text=self._spot_text(), bg=o.BG, fg=o.GOLD, font=o._font(9))
        self._spot_label.pack(side="left")
        o._button(body, "Save spot here", self._save_spot).pack(anchor="w", pady=(o._px(3), 0))
        self._radius = self._entry(self._row(body, "Radius (units)"), cfg["radius"])
        self._hunt = self._entry(self._row(body, "Auto Hunt key"), cfg["hunt_key"])
        row = self._row(body, "My Teleport key")
        self._ret = self._entry(row, cfg["return_key"])
        self._hint(row, "back to the spot (after Escape)")
        row = self._row(body, "Escape key")
        self._esc = self._entry(row, cfg["escape_key"])
        self._hint(row, "e.g. Scroll of Escape")
        row = self._row(body, "To Village after (min)")
        self._village = self._entry(row, cfg["village_minutes"])
        self._hint(row, "0 = never, wait for a ress")
        self._stuck = self._entry(self._row(body, "Idle nudge (min)"), cfg["stuck_minutes"])
        self._rest = self._entry(self._row(body, "Rest after escape (min)"), cfg["escape_minutes"])
        self._watch_var = tk.BooleanVar(value=bool(cfg["escape_on_watched"]))
        self._attack_var = tk.BooleanVar(value=bool(cfg["escape_on_attack"]))
        for text, var in (("Escape when a watched (Radar) player is near", self._watch_var),
                          ("Escape when a player attacks me", self._attack_var)):
            tk.Checkbutton(body, text=text, variable=var, bg=o.BG, fg=o.TEXT, selectcolor=o.FIELD,
                           activebackground=o.BG, activeforeground=o.TEXT, font=o._font(8),
                           anchor="w", highlightthickness=0, bd=0).pack(fill="x", pady=(o._px(2), 0))
        self._start_button = o._button(body, "Start", self._toggle, primary=True)
        self._start_button.pack(anchor="w", pady=(o._px(8), o._px(3)))
        self._status = tk.Label(body, text="", bg=o.BG, fg=o.GOLD, font=o._font(9),
                                wraplength=o._px(300), justify="left")
        self._status.pack(anchor="w")
        self._log = tk.Listbox(body, height=6, bg=o.FIELD, fg=o.TEXT, font=o._font(8),
                               relief="flat", highlightthickness=1, highlightbackground=o.FIELD_BORDER,
                               activestyle="none", exportselection=False)
        self._log.pack(fill="x", pady=(o._px(4), 0))

    def _collect(self):
        """The settings as typed (bad numbers keep their last value)."""
        cfg = self._cfg

        def num(entry, old, low):
            try:
                return max(low, float(entry.get().strip()))
            except ValueError:
                return old

        cfg["radius"] = num(self._radius, cfg["radius"], 200)
        cfg["hunt_key"] = self._hunt.get().strip()
        cfg["return_key"] = self._ret.get().strip()
        cfg["escape_key"] = self._esc.get().strip()
        cfg["village_minutes"] = num(self._village, cfg["village_minutes"], 0)
        cfg["stuck_minutes"] = num(self._stuck, cfg["stuck_minutes"], 1)
        cfg["escape_minutes"] = num(self._rest, cfg["escape_minutes"], 0)
        cfg["escape_on_watched"] = bool(self._watch_var.get())
        cfg["escape_on_attack"] = bool(self._attack_var.get())
        return cfg

    def _save_spot(self):
        hwnd = game_hwnd()
        if hwnd not in game_windows():
            self._status.configure(text="Click into the game first.", fg=self._o.DIM)
            return
        self._status.configure(text="Reading your position...", fg=self._o.TEXT)
        threading.Thread(target=self._read_spot, args=(hwnd,), daemon=True).start()

    def _read_spot(self, hwnd):  # off the Tk thread: reads the game's memory
        reader = _mem_reader_for(_window_pid(hwnd))
        pos = _ap_position(reader) if reader is not None else None
        try:
            self.window.after(0, lambda: self._spot_read(pos))
        except Exception:
            pass

    def _spot_read(self, pos):
        if not self.window.winfo_exists():
            return
        if pos is None:
            self._status.configure(text="Couldn't read your position from memory.", fg=self._o.DIM)
            return
        self._cfg["spot"] = {"x": round(pos[0]), "y": round(pos[1]), "z": round(pos[2])}
        save_autopilot_cfg(self._collect())
        self._spot_label.configure(text=self._spot_text())
        self._status.configure(text="Farm spot saved.", fg=self._o.GOLD)

    def _toggle(self):
        if autopilot_on.is_set():
            autopilot_on.clear()
            self._status.configure(text="Stopping...", fg=self._o.DIM)
            return
        cfg = self._collect()
        save_autopilot_cfg(cfg)
        problems = []
        if not cfg.get("spot"):
            problems.append("save your farm spot")
        if spam_key_vk(cfg["hunt_key"]) is None:
            problems.append("set the Auto Hunt key")
        for label, key in (("My Teleport", cfg["return_key"]), ("Escape", cfg["escape_key"])):
            if key and spam_key_vk(key) is None:
                problems.append(f"the {label} key isn't one I can press (use 1-0, a letter or F1-F12)")
        hwnd = game_hwnd()
        if hwnd not in game_windows():
            problems.append("click into the game first")
        if problems:
            self._status.configure(text="Can't start: " + "; ".join(problems) + ".", fg=self._o.DIM)
            return
        autopilot_log.clear()
        autopilot_window.set(hwnd)
        autopilot_on.set()

    def _poll(self):
        if not self.window.winfo_exists():
            return
        on = autopilot_on.is_set()
        self._start_button.configure(text="Stop" if on else "Start")
        status = autopilot_status.get()
        if status:
            self._status.configure(text=status, fg=self._o.GOLD if on else self._o.DIM)
        lines = list(autopilot_log)
        key = (len(lines), lines[-1] if lines else None)
        if key != self._shown:
            self._shown = key
            self._log.delete(0, "end")
            for line in lines[-30:]:
                self._log.insert("end", line)
            self._log.see("end")
        self._after = self.window.after(500, self._poll)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        try:
            self.window.after_cancel(self._after)
        except Exception:
            pass
        try:
            save_autopilot_cfg(self._collect())  # keep what was typed
        except Exception:
            pass
        self.window.destroy()
        self._on_close()


class DWM_THUMBNAIL_PROPERTIES(ctypes.Structure):
    _fields_ = [("dwFlags", wt.DWORD), ("rcDestination", wt.RECT), ("rcSource", wt.RECT),
                ("opacity", ctypes.c_ubyte), ("fVisible", wt.BOOL),
                ("fSourceClientAreaOnly", wt.BOOL)]


DWM_TNP_RECTDESTINATION, DWM_TNP_VISIBLE, DWM_TNP_SOURCECLIENTAREAONLY = 0x1, 0x8, 0x10
_dwm = ctypes.WinDLL("dwmapi")
_dwm.DwmRegisterThumbnail.argtypes = [wt.HWND, wt.HWND, ctypes.POINTER(ctypes.c_void_p)]
_dwm.DwmRegisterThumbnail.restype = ctypes.c_long
_dwm.DwmUpdateThumbnailProperties.argtypes = [ctypes.c_void_p,
                                              ctypes.POINTER(DWM_THUMBNAIL_PROPERTIES)]
_dwm.DwmUpdateThumbnailProperties.restype = ctypes.c_long
_dwm.DwmUnregisterThumbnail.argtypes = [ctypes.c_void_p]
_dwm.DwmUnregisterThumbnail.restype = ctypes.c_long
# Own copies of user32/kernel32, so these declarations don't change the others.
_u32 = ctypes.WinDLL("user32")
_k32 = ctypes.WinDLL("kernel32")
_WNDENUMPROC = ctypes.WINFUNCTYPE(wt.BOOL, wt.HWND, wt.LPARAM)
_u32.EnumWindows.argtypes = [_WNDENUMPROC, wt.LPARAM]
_u32.IsWindowVisible.argtypes = [wt.HWND]
_u32.IsIconic.argtypes = [wt.HWND]
_u32.IsWindow.argtypes = [wt.HWND]
_u32.ShowWindow.argtypes = [wt.HWND, ctypes.c_int]
_u32.GetWindow.argtypes = [wt.HWND, ctypes.c_uint]
_u32.GetWindow.restype = wt.HWND
_u32.GetWindowTextLengthW.argtypes = [wt.HWND]
_u32.GetClientRect.argtypes = [wt.HWND, ctypes.POINTER(wt.RECT)]
_u32.ClientToScreen.argtypes = [wt.HWND, ctypes.POINTER(POINT)]
_u32.GetWindowThreadProcessId.argtypes = [wt.HWND, ctypes.POINTER(wt.DWORD)]
_k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
_k32.OpenProcess.restype = wt.HANDLE
_k32.QueryFullProcessImageNameW.argtypes = [wt.HANDLE, wt.DWORD, wt.LPWSTR,
                                            ctypes.POINTER(wt.DWORD)]
_k32.CloseHandle.argtypes = [wt.HANDLE]
_k32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
_process_names = {}  # pid -> program file name, lower case
PROCESS_NAME_FORGET = 60.0  # s: Windows reuses process ids, so names are looked up again this often
_process_names_since = [time.monotonic()]


def _process_name(pid):
    if time.monotonic() - _process_names_since[0] > PROCESS_NAME_FORGET:
        _process_names.clear()  # also keeps it from growing with every program ever seen
        _process_names_since[0] = time.monotonic()
    if pid not in _process_names:
        name = ""
        handle = _k32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if handle:
            try:
                buf, size = ctypes.create_unicode_buffer(1024), wt.DWORD(1024)
                if _k32.QueryFullProcessImageNameW(handle, 0, buf, ctypes.byref(size)):
                    name = os.path.basename(buf.value).lower()
            finally:
                _k32.CloseHandle(handle)
        _process_names[pid] = name
    return _process_names[pid]


def game_windows():
    """The main window of every running game, oldest game first."""
    found = []

    def check(hwnd, _):
        if _u32.IsWindowVisible(hwnd) and not _u32.GetWindow(hwnd, 4):  # GW_OWNER
            pid = wt.DWORD()
            _u32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            # Check the program first: asking a window for its title waits on
            # that window's program, which may be busy.
            if _process_name(pid.value) in GAME_PROCESS_NAMES and _u32.GetWindowTextLengthW(hwnd):
                found.append((pid.value, hwnd))
        return True

    _u32.EnumWindows(_WNDENUMPROC(check), 0)
    return [hwnd for _, hwnd in sorted(found)]


def client_size(hwnd):
    rect = wt.RECT()
    _u32.GetClientRect(hwnd, ctypes.byref(rect))
    return rect.right, rect.bottom


_u32.PrintWindow.argtypes = [wt.HWND, wt.HDC, wt.UINT]
_u32.PrintWindow.restype = wt.BOOL


def window_picture(hwnd):
    """The picture of a window that may be behind others, asked of Windows
    instead of read off the screen: (width, height, BGRA pixel bytes), top row
    first. None if there's none to have (minimized, or the call failed)."""
    width, height = client_size(hwnd)
    if _u32.IsIconic(hwnd) or width <= 0 or height <= 0:
        return None
    screen_dc = user32.GetDC(None)
    mem_dc = gdi32.CreateCompatibleDC(screen_dc)
    bitmap = gdi32.CreateCompatibleBitmap(screen_dc, width, height)
    old = gdi32.SelectObject(mem_dc, bitmap)
    try:
        if not _u32.PrintWindow(hwnd, mem_dc, 3):  # PW_CLIENTONLY | PW_RENDERFULLCONTENT
            return None
        header = BITMAPINFOHEADER()
        header.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        header.biWidth = width
        header.biHeight = -height  # negative = top-down rows
        header.biPlanes = 1
        header.biBitCount = 32
        header.biCompression = BI_RGB
        pixels = ctypes.create_string_buffer(width * height * 4)
        if not gdi32.GetDIBits(mem_dc, bitmap, 0, height, pixels,
                               ctypes.byref(header), DIB_RGB_COLORS):
            return None
        return width, height, pixels.raw
    finally:
        gdi32.SelectObject(mem_dc, old)
        gdi32.DeleteObject(bitmap)
        gdi32.DeleteDC(mem_dc)
        user32.ReleaseDC(None, screen_dc)


def switch_to_game(hwnd):
    """Bring this game window to the front (restoring it if minimized) and
    make it the game the overlay buttons work on."""
    if _u32.IsIconic(hwnd):
        _u32.ShowWindow(hwnd, 9)  # SW_RESTORE
    game_window.set(hwnd)
    activate_window(hwnd)
    print(f"MULTIBAR: switched to game window {hwnd}.")


class InstancesSidebar:
    """MULTIVIEW sidebar: a column at the right edge of the screen with a
    live preview of every game window (drawn by Windows itself, like the
    taskbar previews). Click a preview to switch to that game; the game you're
    on has an accent frame, an accent number badge and "Active" beside its
    name."""

    # The same palette as the main panel.
    BG = "#15171b"
    TILE = "#1c1f25"
    EDGE = "#2a2d34"  # tile frame
    HOVER = "#4a505c"  # tile frame under the mouse
    LINE = "#23262c"  # under the title
    ACCENT = "#c9a25a"  # the active game
    ON_ACCENT = "#2a1f08"  # text on the accent
    GOLD = "#e0bd7a"
    TEXT = "#eceef2"
    SOFT = "#c4c8d0"  # names of the other games
    MUTED = "#8b919c"
    FONT = "Segoe UI"

    def __init__(self, overlay, on_close):
        o = self._o = overlay
        self._on_close = on_close
        self._hwnds = None
        self._hover = None  # game window whose preview is under the mouse
        self._tiles = []  # [[hwnd, frame, dot, label, thumbnail handle]]

        top = self.window = tk.Toplevel(o.root)
        top.title("MultiView")
        top.overrideredirect(True)
        top.attributes("-topmost", True)  # no -alpha: Windows won't draw previews in it
        top.configure(bg=self.BG, highlightthickness=1,
                      highlightbackground=self.EDGE, highlightcolor=self.EDGE)

        # It is docked to the right edge of the screen. The chevron strip on its
        # left tucks it away into the edge (it slides out to the right, leaving
        # just a small chevron tab) and brings it back - like the taskbar's
        # "Show hidden icons".
        self._collapsed = False
        self._slide_after = None
        self._chevrons = ("\uE76C", "\uE76B") if o.ICON_FONT else ("\u203A", "\u2039")
        chevron_font = (o.ICON_FONT, -o._px(11)) if o.ICON_FONT else (self.FONT, -o._px(16))
        self._handle = tk.Label(top, text=self._chevrons[0], bg=self.TILE, fg=self.SOFT,
                                font=chevron_font, cursor="hand2", padx=o._px(5), bd=0)
        self._handle.pack(side="left", fill="y")
        self._handle.bind("<Button-1>", lambda _e: self.toggle_collapsed())
        self._handle.bind("<Enter>", lambda _e: self._handle.configure(fg=self.GOLD))
        self._handle.bind("<Leave>", lambda _e: self._handle.configure(fg=self.SOFT))
        content = tk.Frame(top, bg=self.BG)
        content.pack(side="left", fill="both", expand=True)

        header = tk.Frame(content, bg=self.BG, padx=o._px(12), pady=o._px(8))
        header.pack(fill="x")
        top.after(60, lambda: round_window_corners(top))
        title = tk.Label(header, text="MultiView", bg=self.BG, fg=self.TEXT,
                         font=(self.FONT, -o._px(14), "bold"))
        title.pack(side="left")
        self._count = tk.Label(header, text="", bg=self.BG, fg=self.MUTED,
                               font=(self.FONT, -o._px(11)))
        self._count.pack(side="left", padx=(o._px(8), 0))
        # Drag the title bar up or down along the edge; where you leave it is
        # remembered.
        grab = [0]

        def drag_start(event):
            grab[0] = event.y_root - top.winfo_y()

        def drag_move(event):
            _, screen_h = screen_size()
            y = min(max(0, event.y_root - grab[0]), max(0, screen_h - top.winfo_height()))
            top.geometry(f"+{top.winfo_x()}+{y}")

        for handle in (header, title, self._count):
            handle.bind("<ButtonPress-1>", drag_start)
            handle.bind("<B1-Motion>", drag_move)
            handle.bind("<ButtonRelease-1>", lambda _e: self._save_position())
            handle.configure(cursor="sb_v_double_arrow")
        saved = _layout.get("multibar_position")
        self._position = tuple(saved) if isinstance(saved, list) and len(saved) == 2 else None
        close = tk.Label(header, text="✕", bg=self.BG, fg=self.MUTED, cursor="hand2",
                         font=(self.FONT, -o._px(13)))
        close.pack(side="right")
        close.bind("<Button-1>", lambda _e: self.close())
        close.bind("<Enter>", lambda _e: close.configure(fg=self.TEXT))
        close.bind("<Leave>", lambda _e: close.configure(fg=self.MUTED))
        tk.Frame(content, bg=self.LINE, height=1).pack(fill="x")

        self._body = tk.Frame(content, bg=self.BG, padx=o._px(10), pady=o._px(10))
        self._body.pack(fill="both", expand=True)
        top.update_idletasks()
        self._dest = user32.GetParent(top.winfo_id())
        try:
            style = user32.GetWindowLongPtrW(self._dest, GWL_EXSTYLE)
            user32.SetWindowLongPtrW(self._dest, GWL_EXSTYLE, style | WS_EX_TOOLWINDOW)
        except OSError:
            pass  # cosmetic only
        self._discover_after = None
        self._preview_width = layout_value("multibar", INSTANCE_PREVIEW_WIDTH)
        grip_theme = ScaledTheme(o, o.scale)
        grip_theme.BG, grip_theme.DIM = self.BG, self.MUTED
        self._grip = ResizeGrip(top, grip_theme, lambda: self._preview_width, self._resize,
                                "multibar", INSTANCE_PREVIEW_WIDTH_RANGE, step=10, corner="sw")
        self._poll()
        self._start_discovery()
    def _dock_x(self):
        """Where the window's left edge belongs: flush with the right edge of
        the screen, or - tucked away - with only the chevron strip showing."""
        top = self.window
        screen_w, _ = screen_size()
        if self._collapsed:
            return screen_w - (self._handle.winfo_width() + 1)
        return screen_w - max(top.winfo_width(), top.winfo_reqwidth())

    def _clip_to_tab(self, clip):
        """Tucked away, show only a small tab round the chevron instead of a
        strip as tall as the whole bar (clip=False: the whole window again)."""
        try:
            region = 0
            if clip:
                top, tab = self.window, self._o._px(48)
                mid = top.winfo_height() // 2
                region = ctypes.windll.gdi32.CreateRectRgn(
                    0, max(0, mid - tab // 2), self._handle.winfo_width() + 2, mid + tab // 2)
            user32.SetWindowRgn(wt.HWND(self._dest), wt.HANDLE(region), True)
            if not clip:
                round_window_corners(self.window)
        except Exception:
            pass  # cosmetic only

    def toggle_collapsed(self):
        """The chevron: slide the bar out into the right edge, or back in."""
        if self._slide_after:
            self.window.after_cancel(self._slide_after)
            self._slide_after = None
        self._collapsed = not self._collapsed
        self._handle.configure(text=self._chevrons[1 if self._collapsed else 0])
        if not self._collapsed:
            self._clip_to_tab(False)  # the whole bar slides back in
        top = self.window
        self._slide(top.winfo_x(), self._dock_x(), time.monotonic())

    def _slide(self, start, target, began, seconds=0.2):
        top = self.window
        p = min(1.0, (time.monotonic() - began) / seconds)
        eased = 1 - (1 - p) ** 3  # fast at first, settling at the end
        top.geometry(f"+{round(start + (target - start) * eased)}+{top.winfo_y()}")
        if p < 1.0:
            self._slide_after = top.after(12, lambda: self._slide(start, target, began, seconds))
        else:
            self._slide_after = None
            if self._collapsed:
                self._clip_to_tab(True)

    def _resize(self, width):
        """Resize grip: bigger or smaller previews."""
        self._preview_width = width
        self._rebuild(self._hwnds)
        self._grip.widget.lift()

    # Bring each game whose name isn't known yet to the front, one at a time,
    # keeping it there until its name has been read (or NAME_DISCOVERY_TIMEOUT
    # passes), then go back to the game you were on.
    NAME_DISCOVERY_TIMEOUT = 8.0  # seconds per game

    def _start_discovery(self):
        self._todo = [h for h in game_windows() if h not in character_names]
        if not self._todo:
            return
        self._return_to = game_hwnd()
        self._current = None
        name_discovery.set()
        print(f"MULTIBAR: reading the names of {len(self._todo)} game(s).")
        self._discover()

    def _discover(self):
        now = time.monotonic()
        current = self._current
        if current is None or current in character_names or now > self._deadline \
                or not _u32.IsWindow(current):
            if current is not None and current not in character_names:
                print(f"MULTIBAR: couldn't read the name of game window {current}.")
            if not self._todo:
                self._end_discovery()
                return
            self._current = self._todo.pop(0)
            self._deadline = now + self.NAME_DISCOVERY_TIMEOUT
            switch_to_game(self._current)
        elif user32.GetForegroundWindow() != current:
            activate_window(current)  # something else came to the front: keep it there
        self._discover_after = self.window.after(200, self._discover)

    def _end_discovery(self):
        name_discovery.clear()
        self._discover_after = None
        if self._return_to and _u32.IsWindow(self._return_to):
            switch_to_game(self._return_to)

    def _poll(self):
        hwnds = game_windows()
        if hwnds != self._hwnds:
            self._rebuild(hwnds)
        self._restyle()
        # Where each live preview is on screen, so the phone can be sent them.
        tiles = []
        for hwnd, canvas in getattr(self, "_canvases", []):
            if canvas.winfo_exists() and canvas.winfo_ismapped():
                tiles.append((hwnd, canvas.winfo_rootx(), canvas.winfo_rooty(),
                              canvas.winfo_width(), canvas.winfo_height()))
        multibar_tiles.set(tiles)
        self._after = self.window.after(500, self._poll)

    def _restyle(self):
        """Accent frame, badge and "Active" on the game you're on, a lighter
        frame under the mouse, and each game's character name."""
        front = game_hwnd()
        o = self._o
        for n, (hwnd, frame, badge, label, _) in enumerate(self._tiles, 1):
            on = hwnd == front
            edge = self.ACCENT if on else self.HOVER if hwnd == self._hover else self.EDGE
            frame.configure(highlightbackground=edge, highlightcolor=edge)
            badge.configure(bg=self.ACCENT if on else self.EDGE,
                            fg=self.ON_ACCENT if on else self.SOFT)
            label.configure(fg=self.TEXT if on else self.SOFT,
                            font=(self.FONT, -o._px(12), "bold" if on else "normal"),
                            text=character_names.get(hwnd) or f"Game {n}")
            self._active_notes[hwnd].configure(text="Active" if on else "")
        n = len(self._tiles)
        self._count.configure(text=f"{n} game{'s' if n != 1 else ''}")

    def _save_position(self):
        top = self.window
        top.update_idletasks()  # let the last move land first
        screen_w, _ = screen_size()
        self._position = (screen_w, top.winfo_rooty())  # only its height along the edge matters
        save_layout_value("multibar_position", list(self._position))

    def _set_hover(self, hwnd):
        self._hover = hwnd
        self._restyle()

    def _unregister(self):
        for *_, thumb in self._tiles:
            if thumb:
                _dwm.DwmUnregisterThumbnail(thumb)
        self._tiles = []

    def _rebuild(self, hwnds):
        o, top = self._o, self.window
        self._hwnds = hwnds
        self._unregister()
        for child in self._body.winfo_children():
            child.destroy()
        if not hwnds:
            tk.Label(self._body, text="No Lineage II windows found", bg=self.BG, fg=self.MUTED,
                     font=(self.FONT, -o._px(12)), padx=o._px(10), pady=o._px(10)).pack()

        _, screen_h = screen_size()
        sizes = [client_size(h) for h in hwnds]
        sizes = [(w, h) if w > 0 and h > 0 else (16, 9) for w, h in sizes]
        # Shrink the previews when they wouldn't all fit on the screen.
        width = self._preview_width
        if sizes:
            room = screen_h - o._px(80) - len(sizes) * o._px(40)
            width = min(width, int(room / sum(h / w for w, h in sizes)))
        canvases = []
        self._active_notes = {}  # game window -> the "Active" note beside its name
        self._canvases = []  # [(game window, its preview canvas)], for the phone
        for n, (hwnd, (cw, ch)) in enumerate(zip(hwnds, sizes), 1):
            height = max(1, round(width * ch / cw))
            frame = tk.Frame(self._body, bg=self.TILE, highlightthickness=2,
                             highlightbackground=self.EDGE, cursor="hand2")
            frame.pack(pady=(0 if n == 1 else o._px(8), 0))
            canvas = tk.Canvas(frame, width=width, height=height, bg=self.TILE,
                               highlightthickness=0, cursor="hand2")
            canvas.pack()
            canvas.create_text(width // 2, height // 2, text="minimized",
                               fill=self.MUTED, font=(self.FONT, -o._px(12)))
            caption = tk.Frame(frame, bg=self.TILE, padx=o._px(8), pady=o._px(6),
                               cursor="hand2")
            caption.pack(fill="x")
            # Its number (the order of the previews) in a small badge.
            dot = tk.Label(caption, text=str(n), bg=self.EDGE, fg=self.SOFT, width=2,
                           font=(self.FONT, -o._px(10), "bold"), cursor="hand2",
                           padx=o._px(2), pady=o._px(1), bd=0)
            dot.pack(side="left")
            note = tk.Label(caption, text="", bg=self.TILE, fg=self.GOLD, cursor="hand2",
                            font=(self.FONT, -o._px(10)), bd=0)
            note.pack(side="right")
            self._active_notes[hwnd] = note
            label = tk.Label(caption, text=f"Game {n}", bg=self.TILE, fg=self.SOFT,
                             font=(self.FONT, -o._px(12)), cursor="hand2", anchor="w")
            label.pack(side="left", fill="x", expand=True, padx=(o._px(8), 0))
            for widget in (frame, canvas, caption, dot, label, note):
                widget.bind("<Button-1>", lambda _e, h=hwnd: switch_to_game(h))
                widget.bind("<Enter>", lambda _e, h=hwnd: self._set_hover(h))
                widget.bind("<Leave>", lambda _e: self._set_hover(None))
            canvases.append(canvas)
            self._canvases.append((hwnd, canvas))
            self._tiles.append([hwnd, frame, dot, label, None])

        top.update_idletasks()
        screen_w, _ = screen_size()
        w, h = top.winfo_reqwidth(), top.winfo_reqheight()
        # Docked to the right edge of the screen: at the height you dragged it
        # to, else in the middle. Tucked away, only the chevron strip shows.
        if self._position:
            y = min(max(0, self._position[1]), max(0, screen_h - h))
        else:
            y = max(0, (screen_h - h) // 2)
        x = screen_w - (self._handle.winfo_reqwidth() + 1 if self._collapsed else w)
        top.geometry(f"+{x}+{y}")
        top.update_idletasks()
        if self._collapsed:
            self._clip_to_tab(True)
        # Ask Windows to draw each game into its canvas.
        for tile, canvas in zip(self._tiles, canvases):
            thumb = ctypes.c_void_p()
            if _dwm.DwmRegisterThumbnail(self._dest, tile[0], ctypes.byref(thumb)) != 0:
                continue
            x, y = canvas.winfo_rootx() - top.winfo_rootx(), canvas.winfo_rooty() - top.winfo_rooty()
            props = DWM_THUMBNAIL_PROPERTIES()
            props.dwFlags = DWM_TNP_RECTDESTINATION | DWM_TNP_VISIBLE | DWM_TNP_SOURCECLIENTAREAONLY
            props.rcDestination = wt.RECT(x, y, x + canvas.winfo_width(), y + canvas.winfo_height())
            props.fVisible = props.fSourceClientAreaOnly = True
            _dwm.DwmUpdateThumbnailProperties(thumb, ctypes.byref(props))
            tile[4] = thumb
        self._restyle()
    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        if self._collapsed and not self._slide_after:  # tucked away: only its tab
            tab, mid = self._o._px(48), w.winfo_height() // 2
            return (w.winfo_rootx(), w.winfo_rooty() + max(0, mid - tab // 2),
                    self._handle.winfo_width() + 2, tab)
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        multibar_tiles.set([])
        if self._slide_after:
            self.window.after_cancel(self._slide_after)
        self.window.after_cancel(self._after)
        if self._discover_after:
            self.window.after_cancel(self._discover_after)
            self._end_discovery()
        self._unregister()
        self.window.destroy()
        self._on_close()


def round_rect(canvas, x0, y0, x1, y1, radius, **kw):
    """A rectangle with rounded corners on a Canvas."""
    r = max(0, min(radius, (x1 - x0) // 2, (y1 - y0) // 2))
    points = [x0 + r, y0, x1 - r, y0, x1, y0, x1, y0 + r, x1, y1 - r, x1, y1,
              x1 - r, y1, x0 + r, y1, x0, y1, x0, y1 - r, x0, y0 + r, x0, y0]
    return canvas.create_polygon(points, smooth=True, **kw)


def round_window_corners(window):
    """Windows 11: give a borderless overlay window the system's rounded
    corners (older Windows just keeps them square)."""
    try:
        hwnd = user32.GetParent(window.winfo_id())
        preference = ctypes.c_int(2)  # DWMWCP_ROUND
        ctypes.windll.dwmapi.DwmSetWindowAttribute(  # DWMWA_WINDOW_CORNER_PREFERENCE
            wt.HWND(hwnd), 33, ctypes.byref(preference), ctypes.sizeof(preference))
    except Exception:
        pass  # cosmetic only


class GameButton(tk.Canvas):
    """A flat button with rounded corners. Styles: "normal" (dark), "ok" (the
    accent - the window's main action) and "cancel" (red). configure(text=...,
    fg=...) works like on a Label, so callers can change its text and text
    colour; an "ok" button told to be red turns into a red Stop button."""

    def __init__(self, parent, theme, text, command, style="normal", font=None,
                 padx=12, pady=5):
        import tkinter.font as tkfont
        self._theme, self._style, self._text = theme, style, text
        self._fg, self._hover, self._command = None, False, command
        self._font = font
        metrics = tkfont.Font(font=font)
        super().__init__(parent, bg=parent["bg"], highlightthickness=0, bd=0, cursor="hand2",
                         width=metrics.measure(text) + 2 * padx + 2,
                         height=metrics.metrics("linespace") + 2 * pady + 4)
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: self._set_hover(True))
        self.bind("<Leave>", lambda _e: self._set_hover(False))
        self.bind("<Button-1>", lambda _e: self._command())

    def _set_hover(self, hover):
        self._hover = hover
        self._draw()

    def _draw(self):
        self.delete("all")
        w, h = self.winfo_width(), self.winfo_height()
        if w < 4 or h < 4:
            return
        theme = self._theme
        style = self._style
        if style == "ok" and self._fg == theme.RED:
            style = "cancel"  # the main button while it means Stop
        fill, outline, text = theme.BUTTON_STYLES[style]
        if self._hover:
            fill, outline = theme.BUTTON_HOVER_STYLES[style]
        if text is None or (style == "normal" and self._fg):
            text = self._fg or theme.BUTTON_TEXT
        round_rect(self, 0, 0, w - 1, h - 1, round(6 * theme.scale), fill=fill, outline=outline)
        self.create_text(w // 2, h // 2, text=self._text, fill=text, font=self._font)

    def configure(self, cnf=None, **kw):
        text, fg = kw.pop("text", None), kw.pop("fg", None)
        if text is not None:
            self._text = text
        if fg is not None:
            self._fg = fg
        result = super().configure(cnf, **kw) if (cnf or kw) else None
        self._draw()
        return result

    config = configure


class TileButton(tk.Canvas):
    """A square-ish button for the main panel: an icon over a short label, on
    a rounded tile. set(active=True) outlines it in the accent (the feature is
    on); set(danger=True) in red; set(label=...) changes the label."""

    def __init__(self, parent, theme, label, icon, command):
        import tkinter.font as tkfont
        self._theme, self._label, self._icon, self._command = theme, label, icon, command
        self._active = self._danger = self._hover = False
        self._font = theme._font(8)
        size = theme._px(15)
        self._icon_font = (theme.ICON_FONT, -size) if theme.ICON_FONT and icon else None
        text = tkfont.Font(font=self._font)
        self._pad = theme._px(7)
        self._icon_height = size + theme._px(4) if self._icon_font else 0
        super().__init__(parent, bg=parent["bg"], highlightthickness=0, bd=0, cursor="hand2",
                         width=text.measure("MultiView") + 2 * self._pad,
                         height=self._icon_height + text.metrics("linespace") + 2 * self._pad)
        self.bind("<Configure>", lambda _e: self._draw())
        self.bind("<Enter>", lambda _e: self._set_hover(True))
        self.bind("<Leave>", lambda _e: self._set_hover(False))
        self.bind("<Button-1>", lambda _e: self._command())

    def _set_hover(self, hover):
        self._hover = hover
        self._draw()

    def set(self, label=None, active=None, danger=None):
        state = (self._label if label is None else label,
                 self._active if active is None else bool(active),
                 self._danger if danger is None else bool(danger))
        if state != (self._label, self._active, self._danger):
            self._label, self._active, self._danger = state
            self._draw()

    def _draw(self):
        self.delete("all")
        w, h = self.winfo_width(), self.winfo_height()
        if w < 4 or h < 4:
            return
        theme = self._theme
        fill, outline = (theme.BUTTON_HOVER_STYLES if self._hover else theme.BUTTON_STYLES)["normal"][:2]
        colour = theme.BUTTON_TEXT
        if self._danger:
            outline, colour = theme.RED, theme.RED
        elif self._active:
            outline, colour = theme.ACCENT, theme.GOLD
        round_rect(self, 0, 0, w - 1, h - 1, round(8 * theme.scale), fill=fill, outline=outline)
        if self._icon_font:
            self.create_text(w // 2, self._pad + self._icon_height // 2, text=self._icon,
                             fill=colour, font=self._icon_font)
        self.create_text(w // 2, h - self._pad, text=self._label, fill=colour,
                         font=self._font, anchor="s")


class NameBanner(tk.Canvas):
    """The dark name banner from the game's chat window: a horizontal dark
    gradient with a faint diamond pattern and a gold name in the middle."""

    def __init__(self, parent, theme, height, font):
        # width=10: just fill whatever width the window has (packed with fill="x").
        super().__init__(parent, bg=theme.FIELD, height=height, width=10, highlightthickness=1,
                         highlightbackground=theme.FIELD_BORDER, bd=0)
        self._theme, self._font = theme, font
        self._text, self._fg = "", theme.GOLD
        self.bind("<Configure>", lambda _e: self._draw())

    def set(self, text, fg):
        if (text, fg) != (self._text, self._fg):
            self._text, self._fg = text, fg
            self._draw()

    def _draw(self):
        self.delete("all")
        w, h = self.winfo_width(), self.winfo_height()
        if w < 4:
            return
        # Dark at the edges, a little lighter in the middle.
        for x in range(0, w, 4):
            t = 1 - abs(x / w - 0.5) * 2
            level = int(12 + 18 * t)
            self.create_rectangle(x, 0, x + 4, h, width=0,
                                  fill=f"#{level:02x}{level - 1:02x}{max(0, level - 3):02x}")
        for x in range(-h, w + h, h):  # faint diamonds
            self.create_line(x, 0, x + h, h, fill="#2a2621")
            self.create_line(x + h, 0, x, h, fill="#2a2621")
        self.create_text(w // 2, h // 2, text=self._text, fill=self._fg, font=self._font)


# The L2H logo (top left of the overlay) and the "L2 Helper" title in copper
# Rockwell Extra Bold, as base64 PNG pictures, one per overlay size.
HEADER_PICTURES = {  # scale: (logo, title)
    0.75: (
        "iVBORw0KGgoAAAANSUhEUgAAABYAAAAWCAYAAADEtGw7AAAGUklEQVR42lXVeXDcZR3H8c/zPL8ju7/dZK9ks+luc9Ej"
        "NKSdOA201ZYmtY5MRYcSooMyaAFx6uDgoDM62tDCHwhVy4yoOB5VOipUgVoGxVY0tKTWCWJzHy1pjm42e2az1+98Hv+K"
        "0u9fn3++r3/fBDcfZZRwhwsACD/ct6t357baA9EQ3WLpdkgIQJJp+oOUPXZ5JP/GydMXTgNYZozAcQQFwNcgsjb6+0GP"
        "HQUXgPJo3x1P3Lc7eLguKDcsZQQmrpcxt1yBxAgaQio62/yIhKuwmLbjv3x97oXfvDZ4nBBiCvF/nP0PPQau+poaf/Lt"
        "rjcf7A4+8LfLSe83Xozzt/5dEd7aCIZnbaJbEgzmEc+cmhd/PHdDNIVI9Vc+29rTtqFh/9m3p89RSlaOHAEdGIAg/f2g"
        "Tz9FeHVNJPba8dsHfCg3H3p21pquxCRvMES++4kSNDsHS6mGImxQq4x5K4AT72goLMfF1rqs/YcfdslXxjOzdx0+s4cx"
        "svAdR1D65JZe4nChPP/1jlcDKDd/qn/RmmdtckO0lgQ1jlwij5cHdaRSZcwkTPz2YgV2NoOgi6OxJUpmjBb5zoeHrM5b"
        "Q82/OHbgVccRypOv9BJ29PS4eO7xnm/eu6P6Cw98P2EtSy1yKOCGY9uwOTCdBIpqGLauY8WQMKXXYzzlgkmrwIVATbUL"
        "KV1jFy5ds577amsMUCo93/rrO8xTX1/b99HIqfOD8apT71osElSIMMvgTAFlEorQsJzJw1VeQk6XkLK9cMwyjOIqYFZg"
        "m2VosoMrk2mqoShaov5tg+OFk+zwPe1fuvqfxXv9eVscORilXWoSk2NTSLqiYJQhmBvDox067t8RhlQp4NLEIrqk6zi6"
        "P4Bd/hLeHRzCgUgJT93TSHLTGTE2u6J1dq2fpx215O69e2NiIlkUH9mwDkt5G5NSE9xeP5ylSfx4vws9G0OIX1/B4/ui"
        "OLpHw2hWRcyvQZJlLGobUYAHXbc1w+BC7LszLG7x4W4p6Obt76cIyRQETedKAARkzQ/KHRieOvz0H5NYMnO4eMNAU4Bi"
        "e/s6qG8nkK+YALex0QeosFEsrKJU0unI/Cq5Jai2S0XDCZiVAjpiblLjouAcEBAgwkZ1MII3l8ooFgs4tDOIddUqfn7u"
        "KrjbC9vQsbkthl81rKBkC8SXctjU6CN5t4J82Q5IDARgMkbmihgZjsMomSBMQcWhQHwYkqcBD0YN3L/BwYk/L+CldC18"
        "dhpW0cJ7l2ZwdjiJZp+Cvu4WjE1l4PbUocHDQEsVng3UuGAYtiiVbMiEQzWyiOmT6K3PYasxjC9u8+D1oRRO3ZCxu9WF"
        "bk8GMwkDlVIFZwu1mMoLxBMVxLO68GkSLEdk6dhceXS9zxGtYYUH3BK2bIzi2V3A93Z7IQyOg5t9yBQ5dt4WxUsHw3ik"
        "uQLDoWgNKfBKApGQHzWuKgRVoL3Jz2N+WUzPFUZZU6yuZjVTuctMm8gWdDIym0EiXUIiUUA2lcPSKsfZ6SL+NZWCVCji"
        "L6NJXFs1oQiCpZyOKwuLCEk2KhUL86kS4hVOJ7L8BIGnvvZr3YHxtqg78NjvSsQX8BNBCJhegMooSrIXiscPIhyYiQ+g"
        "aB4Q1QNd18EohSIzCEKRy2TEDz6niInrevbEmcytDGaxLJhPOtjp3hfwe+z300EWDtdB9oZAPEF4PTVQGYOqqKgKRKBo"
        "figuDW5PDVweL6q0aqSLDr68y7bbg0L60fmVp7P5G2+x3l6wcwM9/0wWr37ysW4tZjmGdXFKZy5VhSpRCO5ACEAIDggO"
        "IgQIOBgAw3AQX07j0Pay9ZkNtvzMmczQezPbH+rtHQcBQAkBF76PxT69KTXwyB6teTTnsn49JEvJsouoigpFYZAYBYSA"
        "5XCYpgXDNFHnroiH7nDsTVpZ/tlAefZPV2v3kNyFBQHQtYJQAnDRtLdxR03y5c93sttb1nlw/hrhw0mGZEEieR2EEKCm"
        "Soig2xRbIxwfbwFdTBh4cbB0eSjb0EcSf58TAAXAyYd7RwAuel9RmkePP9FRXTi8o0Vp2LzeDSExrJYMEDB43RK4ZWFq"
        "QcflWSs+uup+4dp9J4+To+3mGnpT827CAaD9UDhijPWG5dKBoGJskSgJCQHYXKTzXBtb1tU3FtWm0xj9/fLa74dj+l/+"
        "TweWQFuZSwAAAABJRU5ErkJggg=="
        ,
        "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"
    ),
    1.0: (
        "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"
        ,
        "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"
    ),
    1.25: (
        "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"
        ,
        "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"
    ),
    1.5: (
        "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"
        ,
        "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"
    ),
    1.75: (
        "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"
        "reIP8crrr/8HOQZETeK8OYQAAAAASUVORK5CYII="
        ,
        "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"
        "kCBBwsWL/wdpNon1OV18ywAAAABJRU5ErkJggg=="
    ),
    2.0: (
        "iVBORw0KGgoAAAANSUhEUgAAADwAAAA8CAYAAAA6/NlyAAAiYUlEQVR42sWbd5idV3Xuf3vv7/tOnXOm9xmNRr2NJVmW"
        "LDe5YowLxngc4CH00AIP4bkhhEuCrkmIAw5c8pBLQotxQhJAgHETuEtykW01S1YbaTSa3tuZ07+y9/3jHMkyIVwIJPfo"
        "n3lGc769373WXut911qf4HfzUQBKisAAWhuAZLxyWVdzrdhUWBjvCvygE0SjkKpSKBUSgNFB0ehg3hg9rizZpxKtR4am"
        "i/v9+bNHgJSUAAKtjSqvE/y2GxW/5fdLWxJoISU60A1QfePV6+tusVVhS1GF2reubeRt17eTK2RQ2BhMaWFRXtoYjDFI"
        "ZfGPj57lSO80wvMGAxF76aVjk4+gZx9TSk5orTGmtB6g/7sBizLYwLIUvh9siYUTH7z58o7bE/UV1W+/YQmXrq3GRMMo"
        "2wvCErAsgRYCAZjSKZ0DjBCGwDee71EsKkW2yJ5X0/zsxSFGzozM/mzv5E8LfuGbluW95Pv+OY/S5Sf9lwNWUogAIaiv"
        "ar4kXch+5vbLF7/lhqtbufmqJqorCQqeRqqYlEhhOYre4+MMn5nCWBAEAozEiAAhBBKBV/RYvKqRlWuaCAKDEdJYjtCE"
        "bYaOjaidzwzyyK5hnn5l4oGGhrp7BgZO7zPGYAzqN3Xz3xSwJQW+NlQDn3/nGy768LvvWKEWVflmUVtUp7I56RZ8YakY"
        "T+0+S2o2T1VNBQ/smuDxfYNUJSP4RqNEyTT5vE845DCTyvDWazu589oWZqYzNDbXcOUNK/HzC0QTEWPHYnr4TFoePpES"
        "3/zh0eChPa/+A1R8ToqFWW2wAP93DVhs3464568s7Xr+mzZetPTvrl1fv/hPPnARiVAumB+bUfks9I+57NxzBtcXPLIv"
        "xVxO47oB7Uta6Nqwgj0Hp0nnNOlMDiUCLr2ogcnZAutWVLH/hWOkpmaxQxYtVRZvvChBoIv8fvdmOpdXEW+oBEwwMabV"
        "H9+zixePDJztHZj8mG1bOz3Pl2X3Nr8LwNIYY4QQBlV1983XLP7cvf9jPUsbY/7c6JAVuNA/VOC+B3s4POzzymABISTJ"
        "+g58ItQl4R//YisLWXj/X+ynImRx82UJMEUilZXs3DXC//5kFxlX87EvHGQuC5bJsjA1BBiu6LS5fHWct9+5ibrGCuqa"
        "YxAI/4X9o9anv3qA5w6Nfx69sN1oI8oRQv82gKUUQmtjnKvXL73/hmvb3nbLFY260ZqjWDRyalrwvZ39PH98jpPzMbCi"
        "JCsbAPCMpq1O8Nm3tXDdlnq6/7KXU2OGL7ytmsvai9TUVHD3Nw7z9y8meNvVMb7ygUYeeDHNPd+fIpWVCDyENMxPTREy"
        "GRaHZ7hqUyvvevMylq6uJV6X1D29Hvd/f5/c+XTf9w/3175biONuOZLrX5k//0OwUmhtTKxracvD9376ytveeVuznx8b"
        "UqkFKU6cTvPdRwb43otF5lQriapWoolq7EgYY9mgPb78gUZaQ3P0nxpn1I3RN5Slhnke3XmMOpElUxDsG4vyhsvqqBg/"
        "SmN1iNOzitOTkmhFBMeOEI5GEeEk44UIB09OMTsyRcQI2hfVi6YGS1x3ZYtfIeg6empg60w0/hOZy7mmlEHMbwJYbN++"
        "XezatcveuKz1ofv/9vYb1i1RXu+RU7bxw/z9jwa4+19Oc2zKoaJmMRXJSuxYFMtxUFKhteCKLovb1lk8/vBBwuEQm9dU"
        "M5vLs/fAGDff3kVjXPLPT49y8SUt3NGlmeif4tD+Pm69aQn9Mz5T6RC2rVBKYikHx4mgoklODM3z2PMDOCZg/eoaDFpu"
        "WFfvxYRZdvDlkUtS+fwPtm/frnfv3v1rW1hs24a6//7dwRVrmv71K3969W2rOwJvpGfIDhHm/geH+dZTs6jqTiLxBqxw"
        "BCsSQVk2YNAIFC5//a5GZgfOMjGeQyrFrmeO8P43LuLWjXFuvb6d0dFp1rWEuHZlnH+670mqkklyBY9V7RHWrmjmoX1p"
        "LEthkKAUtmNjO2FQMfxQkt17TxEspNl6cQfSUeridfVeQpplZwZzK3708M4d28Aa+CVW/mWAreFh6UejtXd/6K7VH73z"
        "xgbv1OFeW7thvvVAP9/ZNY+o6SAcThKOJ3CiUYwQYEyJPQmBNJqV9jRD/fOM5iUqEuPBl9OoXIH++YDGcEB7WzUPPjvM"
        "kWMTPHEKli6uZTilyc2kmE8H7B0OYwlV4iglhoJSCiwFGGSkir0HBlD5NFvWt2CkUZdsXeT19aW6jvQH8myQf1obY/3i"
        "fVb/jlRIEcTjtTe+47a13/rke9f6Y6dOW45xxN//uI9v7krh1CzFsh3CsSSWY6ONeV0IFEKiTcANHTkKWvHqVBhfRnlh"
        "NMSitnoeemmci5IugxMF/u7JFHWNTTw3YrG4LsHAnGZxjYUOBC+OVSCFeF1YNRiUslHCRmuDClXxwoE+bDfDhrWNCKnk"
        "+q6OoKc3dc1YynqxmJ8/XcZofhlgsX37dg4d2lV51dr2n33xY2srcuP9IhKOy6cPFfjST0cJVy/GCoWJxCtQTokXCyHK"
        "GxOAOM8Y22Iu2kgODPgMZB2INtI3tsBlaxPUxMN859l5nNo2DvbnCSeayLsenlekpTLERD5Ez3wIKcV5+wohEEJgjEFY"
        "FkqVDlaXQceEz+YNLSIZ81nZEOLFl/uuSXvyu3/6p8XChdf5PODu7m719a9/XTs69pWvfPqK65rj+cAtFNXYrOITf/sK"
        "OrGYcCROKBbBskNgNOcSn7jgCIUQKCl54VSGsxM56qujnJlTREIR3rQxRiSk+N6eUZa1JNm4sor6mjiDszCV1iyus9nd"
        "53JwLEIoEgFTtvAFhhYlmYVUNkJKMJqicTh0+Ax3XNNBLOSK+oZwEDGq8gdP9iZ27zGPdIM6Xt6iAugGteP48cCORtd/"
        "9sPbvvGmS6vMaP+wqm1sEF+47yj7B21iVQ1YtoMTDp1343OAL7QAZfDhcIJ0YDORlcTjVUCBjU0up85MMzYvaK110MUs"
        "YUdyZlpihxMMTLtop4pwtAKjDVqYEl5hLqAN4rxgksrG+D7SaOYzaSaGp9i2uRkhfLF8Wa2endUX7z8x9dBx9Ng51z4H"
        "WDwrpamLxL/5pT+7emUwccbEoxH57YcH+e4zWeL1i7CUOh+gRPnbonzk5gLgnN+Oxg7Z2KEwGk3eN5w9M8qt66I0xXxC"
        "2qOtPsYP92XRdhJpAkKRCFKBMUE53p8Xk697fvnylO60FARBgB2r5sDJcWw3xeUb6oVjYypjcbVzz3BL0ff+zRgjzgFW"
        "z0qhtTYb/9fHr7v3xo1xExRdpUWEf/z5FH1zMZI11UQrktihEMqSKCURykJIVVZ45jV9e4HFDQahAW1wHIeijDM5M8M1"
        "KyLUVUXZcaBAStVjK4lQCqEslFRY0kIphVIWlrKwLAupSr+TSoFUSKmwlEJZNk4ogqUErhsgCilu3baMRF2F7Giu0Asp"
        "f/nugwOPSClGjUGJ7m7Uj34kgkvWdNx3102r36NM2vd9be09Ms1Pnp+joqoe1/dLd0opEBJjDGiDLQIqKutwopUYbc7H"
        "UsqUVgqBskIoKUjNDrKQzeO5hiCXxrIMzYtWY4dj+H6RQiGLl5snV/QJjEEK+ZoHG4EwhsAYlDREbAsdGPKehxESKQRe"
        "PoOybDIzw7zzjUu4clMjUhh/fDRv7Xyu/7svvXrmvW+9804llJIEga798w9c1Xv4+FRy7vigWVurRNrTKKEJSgIdNEgB"
        "IQVh20LZDrtHc5wJtdPceTGe5523sjAaoRR+Mc3c2GkCrShO9XNLm6TG1lhWmCeG8wySpKKmhYbOdYz1HGR29FXesriK"
        "WuGTd11ClsK2LALfRWMRCoXoTQc8PjpPS9jh9sVJ8sUsrh8QtkNYEowR5Is+ynLomfXMqm3LRVtrQ+p/ff1nSy0lpy1j"
        "DFKGb4qGVbKyMhwM+L66pD5JfWcTl1+9DoICSBvj5rGUgXCU/T/fx+B4jkcGs6iogzGl4oMRIIRCCInvZpnuPUByYZwP"
        "bqlj2WXNbL1qE/GIjyMkbz06wsET4/ztrsNMGU1FXQvZ6TOsiNtcv3kFl1+znNRcjp6jw1xxzRrGpgrs/9l+6J3jcSxa"
        "Yw43d8RZefUVNLVX8fyuQyxbsojmthpOvDrMkRd6ODI3JaorK4KwYyXDdvgmLyj+szIGuret/PPfu7J61calcf1UX1Y+"
        "fnqBelsgIiEaOtrQ+TxaeyyIMI+9MMiLJ+f48v4xRmUtda3LQdklqyKwjMfw2VdJjr7Cp5dpPnDTOn7v965iw7Y1qLCD"
        "VIpCJkNLaxVXX72eK+tDpI4eod+1KSI5OjaNKGowkpYVnVjhMLqyhp8+cYQjJ0d5bNKnWNkBXpbOSMDQVI76lcuJJaII"
        "yyajHB5/poddJydI1yT443cs1ytbbNE3UtCnhmZ2WEAiZLtbW2oc4ebT6juf2cqm9z3EC/3TVHkZKpvrWREqEG9oYNfL"
        "o4wf6eHn/RmmQtUsWrIBEY6W7rQBZdtMD/VSP3ear//+FjYtc9ChCMXcPEeOuMxnAnQxT2vSoTMkGO0fRyYTfK57FXM7"
        "ethTtZ60CnNkYowVB48Dmjdft5rD83lmewZJYzhrKlncupS+3jy7p2a4Wc0wkzEsi8eIxC0eeO40+eFhBoXFFz95Gclg"
        "QtU0LBLhsNoKJCywujK5oFkHGNeXwhYO2hgKlGii7VjE4mH6hmY5eniYJckQRuRI1C7BDsfxTFBKGkIihMQLPG5qjRNJ"
        "JGDREqyFMY4Neux56lmi+QLSkpypTOJcv5a6aEAOWNTZwZuXDnF2KMVE/VKsdIrqmI0KJH4xRyxSSTIeYiCXx4pVYUUT"
        "RKsaMXqOCsdCKVCO4ujJCU4eHaO5IozMauqbqyieHRZaKlPwZDNWVZfc3Nm06cauOuH5aV3Z1My9/9qLtutKAdKyefTn"
        "RxkYy1NVGaOmLo70A5RlY0eimLIbg8BQEhCOlPx0LM+up15h/+6jTKTCPPDAyzzUO8+OSZefjLv0DEzy8KOH6J/Ockmz"
        "hec43HBtF7XZAfL5HFIItG/QaFJzOX7yw+cJfEPYAltJlBRYdgiFITABymhm5+bJuR5tLbXYQjM5vcCX7t9PsqOV3Nyk"
        "fsOaSrGyIbpJKlG8aHGtIAg8QvE4+05NIUKVKCUICcOqVYs5cGIYy5as6KwrByiJZTsYISmRLoMQ4GufRH0bU04DPxrO"
        "0nNsmIGXTzBRcHmhUMmr4ZU8na/mxEIRlU4xP1cgm8rhSRs3Gifna4ySBLqUARN1CSLJEOs3dCKkwRcWnh3Gc2J4ysE1"
        "giCQ+H4B2y9y8bpmGpoqsIUgm8uz59Ao8WQ1bjFPR7WBYvYimXODTk8bAoMIPJd42EEIha0UEalZs6SSG69chpdNEeSz"
        "CKXKEVmW1ZF5rX6mNcKJ0r5kPae8BPe9MsLQ9DyxcIhwLEFH+xIaG5uYyBVZ1F7FotZacq5NsQiWMChR4k+B0QTaYClB"
        "OGzR2hiluLBAtVegefIoiZOP0zp/jArXZXx2ATwfjGFuLoPrBchAE1KSWCyE1gaBEp4P+SDotHytG6UUaIPQWuMbDdIn"
        "CAwicPE8QTaTpSIRIQgMgRav8TtzAaEvu7XQAcoJUd+xikO9B/jSK5MkLEVVXQ3CCSGlxWzGZ+0li6mqizN8cohMRpLp"
        "76cqEcb3PAKjcb1SuXl63iVZWcfmN26l0Ql4uzSkp+c53TPGxksuZSLrURkOmBhcoGjStNZVMlUbYiEfEOV8rV9IofC1"
        "abS0JokpkXSkIuvmic7PcdUqm65LV2D8NAPD86xYW4lG4gcafQGXN2XjCgHSlFiWCTRWpIL61tWcHuohKEyzpDXMQjZH"
        "y3wvH7xuKW4gOXm4l7ATZfB4P3uPD9NnLyFuRQlmAhASaVlMzWQpTBWob62hEHgIDHWNTVgNDRRDipoawdTwFPlMAMYn"
        "Gcqz8fr13NKT4VVd4uJGlKtcQiUtDGFRFtdSGHzPJ+Zn6OraRKxzMTMDw+QKRVK5HMaAr02ZupdEw4WWNqXQhbRsCDwi"
        "8Soa2lcjTUDWdake3s2fX1Rk67UrGEx5yEDRP5JmpH+SUznDdKICxylJT0e8xsMXhiYwtQX8wOB6AQVHEI9HmBhLYVsS"
        "7fsoqTHCIp8pkqsMc/3aFobOZvDLnRxTooBhq2xa0AJtNBFbcdqK8/kHjvOR8Qybti5Hp2cozuUozqVAlkR46ftl63Iu"
        "cEkkHoWFcVS4EisUIxKLk86mSA68zP/cqNh07SWMF8F1Aw6fmGZicoF9My7P5eI0tyUperrkNcqiOJdGVyoqkjGeem6Q"
        "EJpYSCIR5Ao+vpTMeD43X7EU20tTDAQLWcOLO17hq/uGqF/bikSAeW3PFoaCRiQ5JwjsCFZlNWHvNAN9E6RCCZoimkQo"
        "h6MNljClh2BKlwOBAaS0MG6W4YHDZGbGWLT6cuKJWrILc1SffZnPbrK5+qbNnJnKszCd4+TJCc6MznLad3gql6C+owsl"
        "HebHjpAsemQ9iSUlFoYFN2BhYop8waUno4kqKGpBa1gQlpArtBMhwAskc9kiKpPBDwL88lU1CLQBoylYSoiUMKJBCIOU"
        "FrYlkaVGFZGwRTjwcH3B2ekChVxARUghhC57scFog7IslC7Qe+JltkXnyNTZDKgwuWyKmrN7uOeaJGuu3siZs1OMzBR5"
        "5fAIp2cz/GyiiFvdStuKVYRiDmM9B1kY68FKhLC0wZcWp0fSVMQjNCSjPJfKsXPBIRqrJpdPsbm4QPeiKixLMjXjI6TB"
        "UhIhJVJQLhGVd2oCNEFKSh2MF4pFpC2NsmwyOQ+AgtGElMXFyxtQwHzBYzJbJCQFlpDYdghlOzi2Qrspeg4+w2WVRb76"
        "5hU0W4ZMegbZs4c/2xRm3Ru2cvRsht5hj2f3j/P40BwPL1QQWnQpHZ0rCceiDJ88SGOmlw+urkdrQx6bp/aP4vqKqCMR"
        "2kcKTbSykYaWVSRqWnDKsSQaDpPPB2hj4QfgaY1rIJ/3EEiklEYphW0Yl64V7TszrVHGMYVsmssuasYECwTaoI2m6Hp4"
        "gU9HQ5yuzmryBZdC0WN2cpSZyRGmJ0foPfwCl8bzfP0PryHZVk82H5A9u5+3LpKs37KSFw4M0nNilDNHe5kaG2YhlyUi"
        "NHm3yPj0GGPH93JLdJzHP3UNF9co8n7AZCrHktoQMVkgX3RRQmGMJhSNEamuxIkn0EJjKcmp/hRSOTx/ZIrnj81iOWFs"
        "22bD8jqKmTS27ZjeiSLaDvdZk7ri8M/3jbFtXQLPH+RT71nLPz26H61LAl4KgRKlVOO5Pl5Q5LZ2izMLx8EFRwmsTsEf"
        "3HEFbrHID57o5aQnSJqAd1/TxriMYrJp2ttruHxNDXZIEolEeXRvL88dPYIuCjpbKvjMh97IxEyGbNHgKEGtbdNeaZH2"
        "CljFUskHI5BSopSNUA5+ANoIJidTVMUknW1xfCTZUzM011Tw539wMdmJs2gT4ulDE3jJ5sPW7NTo/kw0YrI5V0ZiFguz"
        "C5zjFtL4OLYkGrKYm0qxeO1iOle3c23IELillqyyBQbFqf5ZRk7289zALAPpPHdfthjfqaX31TGQUKtgIghh+RZWxnDD"
        "Zcu586Z1aK2Zny9ytn+WV549zo975lFCEBMFhAwwppT7TeCWCoWWjUIgTYCQ4BVzXLG6noHhKZYvqkKieeqYh5ACRQFp"
        "CdKTGVnM5s3sZH6/hZ85okXFaMazWuqEMfGKsHCkxM/6rF7eQCqXplh0SSTjDJ0aYr6g8bXAaJ9IxEEqgZv1qYhI1jRV"
        "kM5kuL4mxq3LkgxMp6hJhhHRMNlcgZCvGR4pMD81x9JFtcwXA4quR108wuR0mtOjGU7kA6q1R9eaJmpbqtj/6hjZvMfm"
        "ZY08fXYaHSqA8bCsEIFniCDw01kcS3CiZ4L1y+tZ3lxB+vAs4/OGVmHMZM4WWW2N+JmxI1IpuXB63tq750TKJKLR4Jl9"
        "48SQfOSWzTQvbcEt+CzpaGIqqxFWjMqIQ3XEprYiSkRKYsqiNhEmGg4xMpmmwrJoVgHSsZnJSYZnXPY+18fhw+M8v3+Y"
        "V46NkQ1C5F1DhSVYXJtgLhMwPDTHc/NFZl2Pa9YtoXVpC/1jGQYykkApIjUJNnU0URg8QmZhknx6isBxuPzKFciQoCAc"
        "ikiKQtDS2YTlBvzJXz1DtKIq+PHeCdOXCe1VSi5YRmvmp2cemhpXdy4sNIt7v/k8W2MWoUyaZ1+YJeI4TE8WmE25jHlF"
        "ktESITdCY0uBLUHYFiZSxfDJWaQUhBybYz1z7B/KMbyQwVcGYzSFQBOxbEw6Q2FU0dxSR8pkmJ9Mk/c9+nMuV9RW0GF8"
        "vvdYD7btMJ/yMXOS6cFZkrbN+mSYV84cJJxLccXiag73TJD3YSKnKWiYGpunORHmTQ1xXg5gasYXYxMLYm469ZA0usT7"
        "r7rlltrp44d7P3lbR/I7O0+ZzNC8kJ5H2C4lf21AWaAR5D2/lOOMwJKSc+xyfV0VSyPwxFSaobymScGoqxnSEQrxBiyl"
        "CICwn6M6O0ZrzCKKoD1iY9kOD4+nGCoEbKyKYIoFtIGQhIitMMYQGNAoxgPN2WyBKsdhbUThFj1sWxFIcDHYGiII5j1D"
        "/fJ6c+d1S8RffO9Eqq69benBAwemBaCUUkE40XjfHRuS77npklp/dDZlNbU28e2dfTxzOE9VQyPFYrY8lFWuRZ/rNAhB"
        "fmaYRSpPSAgWnARzdgXKSCwVIhyNEU5UYVkhEBK3mCebmiU1eRYvO8nyZIyMb0jF26lMVJLO50qFhXKvSptSthCixO8w"
        "AVEnhOv7FA0oJSEIsJwQ0yPD3LQlxvve0M7IyDSLaqv9R14ct36wb/a7udTEe7XWyuru7mbHjh3cfMPlX3tqz3Pvun5t"
        "RL5hpUOiWtC/vpUjAyPEYwlMrAqkQErxuqarEBI/Xk26kGM28AiHo9RH4qA1WBZOJEIQaLQAQYATcog0thKLxSikZ5kK"
        "QFoWjdUNyLCDk82D0ZiyFLlwtXM00Q5HiJ9rrgU+XrGAQWDVprmhq4qLWmBZLMqhUzPy6eML+k1vvvFrP/zud+nu7j7f"
        "wZBCSt3Y3P7QtjZx6yfe3BJk0mm1qHMxn/rOUZ446lLXvAwRCWFFYhhtEGjO6Sbt+eggwBiNtEo1a2HE+f8XhnLTRJdV"
        "FiAkvluEwC91A227RPBLf/y62bWSxivBL5XIRbnPZnCzWYTrMj7Uy9uvruQvP7yKQ3tPIkwk+MbOUXV43n54aLj/NqO1"
        "BLQsdw6F0ZoNWy/73O5T2WD3K7M4TtgMDgzwnhvbiFsF8q5XOnnfRSIQRiK1AG2QloXlRLHDMaQKldTJ+R5QCYQo944R"
        "JTqIAdtxsCMRlO1QmisUSFNSN6KsctDloa5zmsyAODeR5nkYA6lMhvp4jndc18SpQz04OObBF0Z5digbbNhy5eeM1nR3"
        "d4vz3cPjx4+b7u5u9eCOH4wtWb2m8VTf9ObVLZEgERKyKmZz6eYV7D7Qj0ccJUunLIVV3ljpbgkjLqh+lPX2rzU+JM43"
        "x84dkZSyLDsv/Pf6vlXg+gReQCGfI27GuffjF5MszFJY8BlfMMG/vLxghSsbvrF3zxPf6e7uVjt27AjOD4cC7NixQwPy"
        "Q+//xGdn7erhbzwxogIT0tn5WdZUzPHXf7COcGGYYt7FuD5B4JUqHpRBS1OK3hc+9D/5Kbk25zW3MK+NVQpEqQwUFClk"
        "M0T0GF/9o4toCaaZnZjH0yF939Njykq2DH/gEx/9LCDL2H7pyIN89NGf5NqaW44f75v8/aStg43La8Xk5KxYVCVZ19XK"
        "ky/3UQxslCgFbKkk4redyf1lgF/XJjXlOSrwfR/jFcilF0ioGb728VU0uFPMjC8QiSXMj58b0S8Oa1VRU3nXv377W0fL"
        "5/8fAjbbtm2z9u178fSq9Rtl79DCNZXK8ztbkmpieo76uGBTVyu79veRLUqksDAmKLm4tC+Y/vvNTuD1B2ZK5cBz5V9K"
        "bmMCH8/18Nwic3PzVMtp/uajK2nwppkemyccifHkoWn/sV5j13Qs+/yRAy98e9u2bdbAwEDwK6d4BgYGDGBNT4w93dy5"
        "ZvXLPdNdlu95y1oSanZ6luaEYOslS3jp0GkymRSICLbjYGQpOEkh/12v+DezaoAo/ywFaAJ0AEHgU0hnKMz10xjPc89H"
        "uqjJjzM9lSUcifLzfZPegycCu6p1yQ9f2ffsH2pzlTUwsDv4dUcPBSCOHj1qvet9f/jI7NDpG+7osr03bmqy/VwaGYnQ"
        "um4du45M85f395DzHKqbW7Esm3O3WFrW+dkMY0ptTCHM6xzAmF8YoxLl1GVEaeRBa4wA380xPTZOhZXlix+5iK2rkvQd"
        "OkaQLxAOx3lw74i3s9fYNZ1Ln/jjj3/tlrvuWuv/R8Om4v8x7a7v/ad7Yzu++dhPF4Z6r9/Q4Pl3bGm2Yo7HfDZHW0cL"
        "p/LV7D4xy6N7RigGYWobmwgCH+WEUNIqVUOVKnX4z+WV84hf20UQ+OjgtSngwPfRvs/k+CiJkMdt21q5YlWMjTVFzp4a"
        "wwmFGE8LHts/7h+dc6xYy+In79q84fZPffnL2V+8t7/RcCmgf3j0qPM3H/qj+ycnpt7WIOf1LWsd1rRXSL+QoaW9gUTL"
        "Ig4OZnniwBQ7njxDRVUDTrS6RCC0JhSOoEIOhoBfGLwqGVUIvGIBt1go1aOFIZeeIpea5n1vWcmWpWG2dFYyNzLO1PAM"
        "TiTG0cGc/j9PD5CWcdl10frvf/SD7333XXfd5f4qsL/m+PB2CXcbwNz6lnfcfabvzOdyY6e4Y0OVf8XKaiuqChQKeZoW"
        "tZAyUYqJBu576Bh7Xx3Htix8X+OLBJ5IEuCX7ne5vXqOk0spsfw5HNIoJSn6PtsuauH9t68klJlAujlmR2eJOQ6uiLD7"
        "8Lj/cE/Rsus6qE7EPv/srie3a2MEbBdwt/6dDIifG9y4+c13vGlifPrvxof7F3dWwuZWFaxrS6rqiI8WEIlFiLa1Eaut"
        "xnU9Kmsq+fHjvfzkqR6ckI0OXp9TLUviegHvvLWLGzbXMT01jx0JkxmdxJ2cIJ8tYrRFPhAcH04Fz/bkVX/GoWVxx9nm"
        "RU0f+8m//dtOXpueNb/TVwC2bdtm7d692+/ufn912st9fnJi/MNjQ/2qzc6ZSzoTekN7TNZFpYhEBL7QBG6BqsYaWlYs"
        "wfV1mSOX77AR5dkuWZq3clMMnjxFNuVh2RZGK9yiYDztmYNn0/rVobwc9iOisbUtqK6t+4dkWHxux44ds+f29F/2kseF"
        "NO2Wu95ziXZznznbe/Yt6bk5EsEU9Uk7uHJZHasabVmdjApBgKcLFAPQgVdmYeI8HwvK44u2klh2BI1gbt43xwazet/g"
        "DJOpQC3Y1VRUVdPR0fGADrx7fv7IA/t+cS//5a/xdHd3y3OLvfNtH9wylZr+4PD4+O2WE6rOTw6gigtYtkVHZSjY0hGi"
        "6GkhpBHKyPPsSRtDYCRGa2Nb0uwfLTA45ym34CFiNajqJnQxO9va2vLTqkTFN7///e+9dAHQ/7bXeF4LZ9u3S4C77y4F"
        "is985gsNp4d6bxwfG78lnytsEUq25+ZmmZ0YQZWEVVnrcl7tnnNrg6G+bQmxRCVe4A/Gws5L9bX1jyzpaHzsnnvumfhl"
        "6/3/eDPtvJuXBch59/r0pz+dPNnb35VZSG8qen6XVKpTGNlooBIIlWlj0WDmEXpca9EXCqkjlbHY/qVLO4588YtfTP2q"
        "5/9nP/8XE4zD/wTzjqMAAAAASUVORK5CYII="
        ,
        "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"
    ),
}


def _load_layout():
    try:
        with open(LAYOUT_PATH, encoding="utf-8") as f:
            layout = json.load(f)
        return layout if isinstance(layout, dict) else {}
    except FileNotFoundError:
        return {}
    except (OSError, ValueError) as e:
        print(f"Overlay sizes: could not read {LAYOUT_PATH} ({e}) - using the defaults.")
        return {}


_layout = _load_layout()


def layout_value(key, default):
    """The saved size of overlay window `key`, or default."""
    value = _layout.get(key, default)
    return value if isinstance(value, (int, float)) else default


def save_layout_value(key, value):
    _layout[key] = value
    try:
        temp_path = LAYOUT_PATH + ".tmp"
        with open(temp_path, "w", encoding="utf-8") as f:
            json.dump(_layout, f, indent=1)
        os.replace(temp_path, LAYOUT_PATH)
    except OSError as e:
        print(f"Overlay sizes: could not save ({e}).")


class ScaledTheme:
    """The overlay's look (colours, fonts, buttons, title bar) at another
    size, so each overlay window can have its own: the Overlay methods run
    with this object as `self`, so they use its `scale`."""

    def __init__(self, overlay, scale):
        self._overlay = overlay
        self.scale = scale

    def __getattr__(self, name):
        attr = getattr(type(self._overlay), name, None)
        if callable(attr) and not isinstance(attr, type):
            return attr.__get__(self)
        return getattr(self._overlay, name)


MINIMAP_DOT_SIZE = 12  # pixels across
MINIMAP_DOT_SHOWN = 2.0  # seconds after the last compass reading it stays shown
minimap_dot = LatestValue()  # (x, y, when): where Auto Walk / Patrol read the cone from


class MinimapDot:
    """A red dot over the game on the middle of the minimap - where Auto Walk
    / Patrol read the camera's cone from (they find it themselves; it moves
    when the minimap changes size, e.g. smaller in towns). Shown while they
    read it; left out of screenshots (Windows 10 2004+), so the helper never
    sees it."""

    KEY = "#010203"  # drawn see-through

    def __init__(self, root):
        top = self.top = tk.Toplevel(root)
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.configure(bg=self.KEY)
        top.attributes("-transparentcolor", self.KEY)
        s = MINIMAP_DOT_SIZE
        canvas = tk.Canvas(top, width=s, height=s, bg=self.KEY, highlightthickness=0)
        canvas.create_oval(1, 1, s - 2, s - 2, fill="#ff2020", outline="#ffffff")
        canvas.pack()
        top.update_idletasks()
        hwnd = user32.GetParent(top.winfo_id())
        try:  # WDA_EXCLUDEFROMCAPTURE
            user32.SetWindowDisplayAffinity(hwnd, 0x11)
        except Exception:
            pass
        # Never takes the focus from the game, and clicks go through it.
        ex = user32.GetWindowLongW(hwnd, -20)  # GWL_EXSTYLE
        user32.SetWindowLongW(hwnd, -20, ex | 0x08000000 | 0x00000020 | 0x00080000)  # NOACTIVATE, TRANSPARENT, LAYERED
        top.withdraw()
        self._shown = False
        self._follow()

    def _follow(self):
        spot = minimap_dot.get()
        show = bool(spot) and time.monotonic() - spot[2] < MINIMAP_DOT_SHOWN
        if show:
            self.top.geometry(f"+{round(spot[0]) - MINIMAP_DOT_SIZE // 2}+{round(spot[1]) - MINIMAP_DOT_SIZE // 2}")
        if show != self._shown:
            self.top.deiconify() if show else self.top.withdraw()
            if show:
                self.top.attributes("-topmost", True)
            self._shown = show
        self.top.after(150, self._follow)


class ResizeGrip:
    """A small ◢ in a bottom corner of an overlay window: drag it to make
    the window bigger or smaller. get() returns the current size value,
    apply(value) rebuilds the window at a new one; the final value is saved
    under `key`. proportional=True: the value is a scale, changed in step
    with the window's width; otherwise it changes 1 per pixel dragged."""

    def __init__(self, window, theme, get, apply, key, value_range, step,
                 proportional=False, corner="se"):
        self._window, self._get, self._apply, self._key = window, get, apply, key
        self._range, self._step, self._proportional = value_range, step, proportional
        self._corner = corner
        self.widget = tk.Label(window, text="◢" if corner == "se" else "◣",
                               cursor="size_nw_se" if corner == "se" else "size_ne_sw",
                               padx=0, pady=0, bd=0)
        self.widget.bind("<ButtonPress-1>", self._press)
        self.widget.bind("<B1-Motion>", self._drag)
        self.widget.bind("<ButtonRelease-1>", self._release)
        self.restyle(theme)

    def restyle(self, theme):
        """Match the window's size and put the grip back on top of it."""
        self.widget.configure(bg=theme.BG, fg=theme.DIM, font=theme._font(8))
        self.widget.place(relx=1 if self._corner == "se" else 0, rely=1, anchor=self._corner,
                          x=-1 if self._corner == "se" else 1, y=-1)
        self.widget.lift()

    def _press(self, event):
        self._start_x, self._start_value = event.x_root, self._get()
        self._start_width = max(1, self._window.winfo_width())
        self._last_apply = 0.0

    def _value(self, event):
        dx = event.x_root - self._start_x
        if self._corner == "sw":
            dx = -dx  # dragging left makes it bigger
        if self._proportional:
            value = self._start_value * (self._start_width + dx) / self._start_width
        else:
            value = self._start_value + dx
        value = round(value / self._step) * self._step
        lo, hi = self._range
        return round(min(hi, max(lo, value)), 3)

    def _drag(self, event):
        value = self._value(event)
        now = time.monotonic()
        if value != self._get() and now - self._last_apply >= 0.08:
            self._last_apply = now
            self._apply(value)

    def _release(self, event):
        value = self._value(event)
        if value != self._get():
            self._apply(value)
        save_layout_value(self._key, self._get())


class Overlay:
    """Always-on-top menu panel showing the script's state, with
    Start/Pause and Quit buttons. Runs on the main thread."""

    # Lineage 2 window style, inspired by the game's "Select Character" and
    # "Chat with Friends" windows (colours measured from screenshots).
    BG = "#15171b"  # window background
    HEADER = BG  # title area
    TITLE_LINE = "#23262c"  # faint line under the title
    BORDER = "#2a2d34"  # 1 px window frame
    FIELD = "#1c1f25"  # cards, panels, text fields, lists
    FIELD_BORDER = "#2a2d34"  # panel frame
    LABEL = "#a7adb8"  # panel labels
    TEXT = "#eceef2"  # titles, normal text
    BUTTON_TEXT = "#dfe2e8"
    DIM = "#8b919c"
    GOLD = "#e0bd7a"  # values, names and whatever is switched on
    ACCENT = "#c9a25a"  # the one accent: the main button, the logo mark, "on" outlines
    ON_ACCENT = "#2a1f08"  # text on the accent
    GREEN = "#7fd08a"
    RED = "#e07a6c"
    CLOSE = "#8b919c"
    # Flat rounded buttons: (fill, outline, text or None = the caller's colour)
    BUTTON_STYLES = {
        "normal": ("#1f232a", "#343842", None),
        "ok": (ACCENT, ACCENT, ON_ACCENT),
        "cancel": ("#2a1c1c", "#6b3a36", RED),
    }
    BUTTON_HOVER_STYLES = {  # (fill, outline) under the mouse
        "normal": ("#272c35", "#4a505c"),
        "ok": ("#d8b36c", "#d8b36c"),
        "cancel": ("#352222", "#8a4a44"),
    }
    # Kept for windows that use plain Tk widgets
    BUTTON = "#1f232a"
    BUTTON_HOVER = "#272c35"
    BUTTON_BORDER = "#343842"
    BUTTON_BORDER_HOVER = "#4a505c"
    FONT = "Segoe UI"
    TITLE_FONT = "Segoe UI"
    ICON_FONT = None  # Windows' icon font, picked once the window exists (None = no icons)

    def __init__(self, on_quit):
        self._on_quit = on_quit
        self._admin = is_admin()
        self._names_editor = None
        self._scan_window = None
        self._trading_post_window = None
        self._target_gear_window = None
        self._autopilot_window = None
        self._instances = None
        self._spam_editor = None
        self._mirror_editor = None
        self._phone_window = None
        self._hover_focus = False  # True while the overlay took focus for a hover

        root = self.root = tk.Tk()
        root.title("L2 Helper")
        root.overrideredirect(True)  # no Windows title bar; we draw our own
        root.attributes("-topmost", True)
        root.attributes("-alpha", OVERLAY_ALPHA)
        root.configure(bg=self.BG, highlightthickness=1,
                       highlightbackground=self.BORDER, highlightcolor=self.BORDER)
        root.geometry(f"+0+{OVERLAY_POSITION[1]}")
        root.report_callback_exception = self._callback_error
        # The game draws its UI at fixed pixel sizes whatever the Windows
        # display scaling, so do the same: 1 pt = 4/3 px (96 DPI), giving the
        # game's 12 px text for 9 pt and its 16 px titles for 12 pt.
        self._pixels_per_point = 4 / 3
        self.scale = layout_value("main", OVERLAY_SCALE)
        self._minimized = False
        import tkinter.font as tkfont
        families = set(tkfont.families(root))
        self.ICON_FONT = next((f for f in ("Segoe Fluent Icons", "Segoe MDL2 Assets")
                               if f in families), None)
        self._ticks = 0
        # The panel is docked to the left edge of the screen. The chevron strip
        # on its right tucks it away into the edge (it slides out to the left,
        # leaving just a small chevron tab) and brings it back - the mirror
        # image of MultiView on the right edge.
        self._tucked = False
        self._slide_after = None
        self._chevrons = ("\uE76B", "\uE76C") if self.ICON_FONT else ("\u2039", "\u203A")
        self._handle = tk.Label(root, text=self._chevrons[0], bg=self.FIELD, fg=self.BUTTON_TEXT,
                                cursor="hand2", bd=0)
        self._style_handle()
        self._handle.pack(side="right", fill="y")  # first, so it is as tall as the panel
        self._handle.bind("<Button-1>", lambda _e: self.toggle_tucked())
        self._handle.bind("<Enter>", lambda _e: self._handle.configure(fg=self.GOLD))
        self._handle.bind("<Leave>", lambda _e: self._handle.configure(fg=self.BUTTON_TEXT))

        self._build_header()
        self._build_rows()
        self._build_buttons()
        self._grip = ResizeGrip(self.root, self, lambda: self.scale, self._rescale,
                                "main", OVERLAY_SCALE_RANGE, step=0.05, proportional=True)

        root.update_idletasks()
        self._make_tool_window()
        # Removing the title bar lets Windows move the window when it first
        # appears, so place it again once it's on screen.
        self._place()
        root.after(100, self._place)
        self._dot = MinimapDot(root)
        self._refresh()
        self._watch_focus()

    # --- layout ---

    def _font(self, points, bold=False):
        """Font scaled by this window's size (negative size = pixels in Tk)."""
        pixels = max(1, round(points * self._pixels_per_point * self.scale))
        return (self.FONT, -pixels, "bold") if bold else (self.FONT, -pixels)

    def _px(self, pixels):
        """Spacing scaled by this window's size."""
        return round(pixels * self.scale)

    def _build_header(self):
        self._header(self.root, "L2 Helper", self.quit, logo=True)

    # --- docked to the left edge, with a chevron to tuck it away ---

    def _style_handle(self):
        font = (self.ICON_FONT, -self._px(11)) if self.ICON_FONT else (self.FONT, -self._px(16))
        self._handle.configure(font=font, padx=self._px(5))

    def _dock_x(self):
        """Flush with the left edge of the screen; tucked away, only the
        chevron strip is left on screen."""
        if self._tucked:
            root = self.root
            return -(max(root.winfo_width(), root.winfo_reqwidth()) - self._handle.winfo_width() - 1)
        return 0

    def _dock_y(self):
        _, screen_h = screen_size()
        y = layout_value("main_y", OVERLAY_POSITION[1])
        return int(min(max(0, y), max(0, screen_h - self.root.winfo_height())))

    def _save_dock_y(self):
        save_layout_value("main_y", self.root.winfo_y())

    def _tab_rect(self):
        """Tucked away: where the chevron tab is on screen (x, y, w, h)."""
        root, tab = self.root, self._px(48)
        mid = root.winfo_height() // 2
        return (0, root.winfo_rooty() + max(0, mid - tab // 2),
                self._handle.winfo_width() + 2, tab)

    def _clip_to_tab(self, clip):
        """Tucked away, show only a small tab round the chevron instead of a
        strip as tall as the whole panel (clip=False: the whole window again)."""
        try:
            region = 0
            if clip:
                root, tab = self.root, self._px(48)
                w, mid = root.winfo_width(), root.winfo_height() // 2
                region = ctypes.windll.gdi32.CreateRectRgn(
                    w - self._handle.winfo_width() - 2, max(0, mid - tab // 2), w, mid + tab // 2)
            user32.SetWindowRgn(wt.HWND(self._hwnd), wt.HANDLE(region), True)
            if not clip:
                round_window_corners(self.root)
        except Exception:
            pass  # cosmetic only

    def _redock(self):
        """After the panel changed size (resized, folded): back against the edge."""
        root = self.root
        root.update_idletasks()
        if self._slide_after:
            return  # it is sliding; that ends in the right place
        root.geometry(f"+{self._dock_x()}+{root.winfo_y()}")
        if self._tucked:
            root.update_idletasks()
            self._clip_to_tab(True)

    def toggle_tucked(self):
        """The chevron: slide the panel out into the left edge, or back in."""
        root = self.root
        if self._slide_after:
            root.after_cancel(self._slide_after)
            self._slide_after = None
        self._tucked = not self._tucked
        self._handle.configure(text=self._chevrons[1 if self._tucked else 0])
        if not self._tucked:
            self._clip_to_tab(False)  # the whole panel slides back in
        self._slide(root.winfo_x(), self._dock_x(), time.monotonic())

    def _slide(self, start, target, began, seconds=0.2):
        root = self.root
        p = min(1.0, (time.monotonic() - began) / seconds)
        eased = 1 - (1 - p) ** 3  # fast at first, settling at the end
        root.geometry(f"+{round(start + (target - start) * eased)}+{root.winfo_y()}")
        if p < 1.0:
            self._slide_after = root.after(12, lambda: self._slide(start, target, began, seconds))
        else:
            self._slide_after = None
            if self._tucked:
                self._clip_to_tab(True)

    def _rescale(self, scale):
        """Resize grip: rebuild the main window's contents at a new size."""
        self.scale = scale
        for child in self.root.winfo_children():
            if child is not self._grip.widget and child is not self._handle \
                    and not isinstance(child, tk.Toplevel):
                child.destroy()
        self._style_handle()
        self._build_header()
        self._build_rows()
        self._build_buttons()
        self._grip.restyle(self)
        if self._minimized:
            self._minimized = False
            self.root.update_idletasks()  # lay it out at the new size, then fold again
            self.toggle_minimized()
        self.root.after_idle(self._redock)

    def toggle_minimized(self):
        """Minimize button: show only the title bar, or everything again.
        (The overlay has no taskbar button, so it folds up instead.)"""
        own = [c for c in self.root.winfo_children()
               if c is not self._grip.widget and c is not self._handle
               and not isinstance(c, tk.Toplevel)]
        header, body = own[0], own[2:]  # the title bar; everything under it and its line
        if not self._minimized:
            # The title bar gets its width from what's under it: keep that width.
            header.configure(width=header.winfo_width(), height=header.winfo_height())
            header.pack_propagate(False)
            self._folded = [(widget, widget.pack_info()) for widget in body
                            if widget.winfo_manager() == "pack"]
            for widget, _ in self._folded:
                widget.pack_forget()
            self._grip.widget.place_forget()
            self._minimized = True
        else:
            for widget, info in self._folded:
                info.pop("in", None)
                widget.pack(**info)
            header.pack_propagate(True)  # fit what's under it again
            self._grip.restyle(self)
            self._minimized = False
        self._minimize_label.configure(text="□" if self._minimized else "—")
        self.root.after_idle(self._redock)

    def _header(self, window, text, on_close, logo=False):
        """Title bar: the title centred, a thin close X on the right, a faint
        line underneath. logo=True (the main panel): the L2 mark on the left
        with the title and a line under it saying which character and how many
        games. Dragging the title bar moves the window."""
        header = tk.Frame(window, bg=self.HEADER)
        header.pack(fill="x")
        window.after(60, lambda: round_window_corners(window))
        close = self._close_label(header, on_close)
        close.pack(side="right")
        if logo:
            # Minimize: fold the window down to its title bar (and back).
            minimize = self._close_label(header, self.toggle_minimized)
            minimize.configure(text="□" if self._minimized else "—", padx=self._px(4))
            minimize.pack(side="right")
            self._minimize_label = minimize
            side = self._px(26)
            mark = tk.Canvas(header, width=side, height=side, bg=self.HEADER,
                             highlightthickness=0, bd=0)
            round_rect(mark, 0, 0, side - 1, side - 1, self._px(7), fill=self.ACCENT,
                       outline=self.ACCENT)
            mark.create_text(side // 2, side // 2, text="L2", fill=self.ON_ACCENT,
                             font=self._font(9, bold=True))
            mark.pack(side="left", padx=(self._px(12), self._px(9)), pady=self._px(9))
            titles = tk.Frame(header, bg=self.HEADER)
            titles.pack(side="left", fill="x", expand=True)
            title = tk.Label(titles, text=text, bg=self.HEADER, fg=self.TEXT, anchor="w",
                             font=self._font(10, bold=True), pady=0, bd=0)
            title.pack(fill="x")
            self._subtitle = tk.Label(titles, text="", bg=self.HEADER, fg=self.DIM, anchor="w",
                                      font=self._font(8), pady=0, bd=0)
            self._subtitle.pack(fill="x")
            self._make_draggable(window, header, mark, titles, title, self._subtitle,
                                 vertical=True, on_release=self._save_dock_y)
            tk.Frame(window, bg=self.TITLE_LINE, height=1).pack(fill="x")
            return header
        # An equal-width spacer on the left keeps the title exactly centred.
        spacer = tk.Label(header, text="✕", bg=self.HEADER, fg=self.HEADER,
                          font=self._font(11), padx=self._px(10))
        spacer.pack(side="left")
        title = tk.Label(header, text=text, bg=self.HEADER, fg=self.TEXT,
                         font=self._font(11, bold=True), pady=self._px(9))
        title.pack(side="left", fill="x", expand=True)
        self._make_draggable(window, header, title, spacer)
        tk.Frame(window, bg=self.TITLE_LINE, height=1).pack(fill="x")
        return header

    def _close_label(self, parent, command):
        close = tk.Label(parent, text="✕", bg=self.HEADER, fg=self.CLOSE,
                         font=self._font(11), padx=self._px(10), cursor="hand2")
        close.bind("<Button-1>", lambda _e: command())
        close.bind("<Enter>", lambda _e: close.configure(fg=self.TEXT))
        close.bind("<Leave>", lambda _e: close.configure(fg=self.CLOSE))
        return close

    def _make_draggable(self, window, *handles, vertical=False, on_release=None):
        """Dragging any of `handles` moves `window` (vertical=True: only up
        and down, for a window docked to a screen edge)."""
        offset = [0, 0]

        def start(event):
            offset[:] = [event.x_root - window.winfo_x(), event.y_root - window.winfo_y()]

        def move(event):
            x = window.winfo_x() if vertical else event.x_root - offset[0]
            window.geometry(f"+{x}+{event.y_root - offset[1]}")

        for handle in handles:
            handle.bind("<ButtonPress-1>", start)
            handle.bind("<B1-Motion>", move)
            if on_release:
                handle.bind("<ButtonRelease-1>", lambda _e: on_release())

    def _build_rows(self):
        outer = tk.Frame(self.root, bg=self.BG, padx=self._px(12), pady=self._px(10))
        outer.pack(fill="x")
        # Status cards: a small caption over the value. Each card has a fixed
        # height and doesn't grow with its text, so a long target name can never
        # resize the window - it just clips.
        cards = tk.Frame(outer, bg=self.BG)
        cards.pack(fill="x")
        gap = self._px(6)
        self._values = {}

        def card(name, row, column, span=1):
            frame = tk.Frame(cards, bg=self.FIELD, height=self._px(46))
            frame.grid(row=row, column=column, columnspan=span, sticky="we",
                       padx=(0 if column == 0 else gap, 0), pady=(0 if row == 0 else gap, 0))
            frame.pack_propagate(False)
            tk.Label(frame, text=name, bg=self.FIELD, fg=self.DIM, font=self._font(8),
                     anchor="w", bd=0, pady=0).pack(fill="x", padx=self._px(10),
                                                    pady=(self._px(6), 0))
            value = tk.Label(frame, text="—", bg=self.FIELD, fg=self.GOLD, anchor="w",
                             font=self._font(10, bold=True), bd=0, pady=0)
            value.pack(fill="x", padx=self._px(10))
            self._values[name] = value

        # Admin / License / Screenshot aren't shown (the license expiry check
        # still runs; _set just skips what isn't there). The clicker's cards
        # are only there while it can be started.
        row = 0
        if SHOW_START:
            card("Clicker", 0, 0)
            card("Clicks", 0, 1)
            row = 1
        card("Target", row, 0, span=2)
        cards.columnconfigure(0, weight=1, uniform="card")
        cards.columnconfigure(1, weight=1, uniform="card")
        # A live status line: what the walker (Auto Walk / Patrol / Paths /
        # Zone) is doing right now - walking, diverting, attacking, Esc off a
        # corpse, waiting for a fight. Blank when nothing is walking. It lives in
        # a FIXED-HEIGHT frame (pack_propagate off) so a longer or shorter
        # message can never resize the helper window - overflow just clips.
        status_box = tk.Frame(outer, bg=self.BG, height=self._px(30))
        status_box.pack(fill="x", padx=(self._px(2), 0), pady=(self._px(6), 0))
        status_box.pack_propagate(False)
        self._status_label = tk.Label(status_box, text="", bg=self.BG, fg=self.DIM,
                                      font=self._font(8), anchor="nw", justify="left",
                                      wraplength=self._px(300))
        self._status_label.pack(fill="both", expand=True)

    def _build_buttons(self):
        """The features as a grid of icon tiles (a tile is outlined in the
        accent while its feature is on), and under it the clicker's Start/Pause
        while that is shown. Quit is the X in the title bar."""
        gap = self._px(6)
        grid = tk.Frame(self.root, bg=self.BG, padx=self._px(12))
        grid.pack(fill="x", pady=(0, self._px(12)))
        columns = 4
        shown = []

        def tile(label, icon, command, show=True):
            button = TileButton(grid, self, label, icon, command)
            if show:
                shown.append(button)
            return button

        # Icons: glyphs of Windows' own icon font (Segoe Fluent Icons / MDL2).
        self._actions_button = tile("Actions", "\uE945", self.open_actions)
        self._spam_button = tile("Spam", "\uE765", self.open_spam_editor)
        self._mirror_button = tile("Dualplay", "\uE8C8", self.open_mirror_editor)
        tile("CP", "\uE716", self.open_cp_editor)
        self._instances_button = tile("MultiView", "\uE8A9", self.toggle_instances)
        self._radar_button = tile("Radar", "\uE81D", self.open_watch)
        tile("Routes", "\uE816", self.open_routes)
        self._phone_button = tile("Phone", "\uE8EA", self.open_phone_window)
        self._geowalk_button = tile("Auto Walk", "\uE805", auto_walk)
        self._patrol_button = tile("Patrol", "\uE8EE", patrol)
        tile("Zone", "\uE707", self.open_zone)
        tile("Follow", "\uE77B", self.open_follow)
        self._ai_button = tile("AI", "\uE99A", self.open_ai)
        tile("Trading post", "\uE719", self.open_trading_post)
        tile("Target gear", "\uE890", self.open_target_gear)
        tile("Autopilot", "\uE768", self.open_autopilot)
        self._walk_button = tile("2 spots", "\uE8AB", autowalk, show=SHOW_TWO_SPOTS)
        self._roam_button = tile("Auto-roam", "\uE909", auto_roam, show=SHOW_AUTO_ROAM)
        if SHOW_SCAN_SHOPS:
            tile("Scan shops", "\uE7BF", self.open_scan_window)
        for i, button in enumerate(shown):
            row, column = divmod(i, columns)
            button.grid(row=row, column=column, sticky="nsew",
                        padx=(0 if column == 0 else gap, 0), pady=(0 if row == 0 else gap, 0))
        for column in range(columns):
            grid.columnconfigure(column, weight=1, uniform="tile")

        self._toggle_button = self._button(self.root, "", clicker_state.toggle, primary=True)
        if SHOW_START:
            grid.pack_configure(pady=(0, gap))
            self._toggle_button.pack(fill="x", padx=self._px(12), pady=(0, self._px(12)))

    def _button(self, parent, text, command, primary=False, dim=False):
        """A two-tone game button (see GameButton). primary = green like the
        game's confirm buttons; dim = red like its Cancel."""
        style = "ok" if primary else "cancel" if dim else "normal"
        return GameButton(parent, self, text, command, style=style, font=self._font(9),
                          padx=self._px(10), pady=self._px(3))

    def _make_tool_window(self):
        """Hide the overlay from the taskbar."""
        try:
            hwnd = self._hwnd = user32.GetParent(self.root.winfo_id())
            style = user32.GetWindowLongPtrW(hwnd, GWL_EXSTYLE)
            user32.SetWindowLongPtrW(hwnd, GWL_EXSTYLE, style | WS_EX_TOOLWINDOW)
        except OSError:
            pass  # cosmetic only

    # --- behaviour ---

    def _watch_focus(self):
        """Keep clicks on the overlay out of the game: while the pointer is
        over an overlay window, make the overlay the window in front (so the
        game doesn't see the click); when it leaves, put the game back in
        front. Also remembers which window is the game."""
        front = user32.GetForegroundWindow()
        if front and not is_own_window(front):
            game_window.set(front)
        if name_discovery.is_set():  # MULTIBAR is putting games in front; don't take it
            self._hover_focus = False
            self.root.after(40, self._watch_focus)
            return
        x, y = cursor_pos()
        over = any(ox <= x < ox + ow and oy <= y < oy + oh
                   for ox, oy, ow, oh in overlay_rects.get() or [])
        if over and not is_own_window(front):
            activate_window(getattr(self, "_hwnd", None))
            self._hover_focus = True
        elif not over and self._hover_focus:
            self._hover_focus = False
            # Leave the focus with an editor window you may be typing in.
            if not (self._names_editor or self._scan_window or self._trading_post_window
                    or self._spam_editor or self._mirror_editor or self._autopilot_window) \
                    and is_own_window(front):
                activate_window(game_window.get())
        self.root.after(40, self._watch_focus)

    def _place(self):
        self.root.geometry(f"+{self._dock_x()}+{self._dock_y()}")

    def open_cp_editor(self):
        """EDIT CP button: open the names editor, or bring it to the front."""
        if self._names_editor:
            self._names_editor.lift()
        else:
            self._names_editor = NamesEditor(self, on_close=self._cp_editor_closed)

    def _cp_editor_closed(self):
        self._names_editor = None

    def open_scan_window(self):
        """SCAN SHOPS button: open the scan window, or bring it to the front."""
        if self._scan_window:
            self._scan_window.lift()
        else:
            self._scan_window = ScanWindow(self, on_close=self._scan_window_closed)

    def _scan_window_closed(self):
        self._scan_window = None

    def open_trading_post(self):
        """TRADING POST button: open the World Trading Post sniper window."""
        if self._trading_post_window:
            self._trading_post_window.lift()
        else:
            self._trading_post_window = TradingPostWindow(self, on_close=self._trading_post_closed)

    def _trading_post_closed(self):
        self._trading_post_window = None

    def open_target_gear(self):
        """TARGET GEAR button: open the on-demand target-equipment reader."""
        if self._target_gear_window:
            self._target_gear_window.lift()
        else:
            self._target_gear_window = TargetGearWindow(self, on_close=self._target_gear_closed)

    def _target_gear_closed(self):
        self._target_gear_window = None

    def open_autopilot(self):
        """AUTOPILOT button: open the autopilot control panel."""
        if self._autopilot_window:
            self._autopilot_window.lift()
        else:
            self._autopilot_window = AutopilotWindow(self, on_close=self._autopilot_closed)

    def _autopilot_closed(self):
        self._autopilot_window = None

    def open_phone_window(self):
        """PHONE button: open the phone connection window, or bring it to the front."""
        if self._phone_window:
            self._phone_window.lift()
        else:
            self._phone_window = PhoneWindow(self, on_close=self._phone_window_closed)

    def _phone_window_closed(self):
        self._phone_window = None

    def open_spam_editor(self):
        """SPAMEDIT button: open the spam keys/speed editor, or bring it to the front."""
        if self._spam_editor:
            self._spam_editor.lift()
        else:
            self._spam_editor = SpamEditor(self, on_close=self._spam_editor_closed)

    def _spam_editor_closed(self):
        self._spam_editor = None

    def toggle_mirror(self):
        """MIRROR button: nobody to copy to yet - choose them first."""
        if not mirror_on.is_set() and not mirror_followers(game_hwnd()):
            print("MIRROR: no character ticked to copy to - opening MirrorEdit.")
            self.open_mirror_editor()
        else:
            mirror()

    def open_mirror_editor(self):
        """MIRROREDIT button: open the mirror keys/characters editor, or bring it to the front."""
        if self._mirror_editor:
            self._mirror_editor.lift()
        else:
            self._mirror_editor = MirrorEditor(self, on_close=self._mirror_editor_closed)

    def _mirror_editor_closed(self):
        self._mirror_editor = None

    def open_actions(self):
        """ACTIONS button: Retaliate / A. Ress / A. Party / P. Ress toggles."""
        if getattr(self, "_actions_window", None):
            self._actions_window.lift()
        else:
            self._actions_window = ActionsWindow(self, on_close=self._actions_closed)

    def _actions_closed(self):
        self._actions_window = None

    def open_ai(self):
        """AI button: the learning agent's steps (Calibrate / Record / Train / Play / Improve)."""
        if getattr(self, "_ai_window", None):
            self._ai_window.lift()
        else:
            self._ai_window = AIWindow(self, on_close=self._ai_closed)

    def _ai_closed(self):
        self._ai_window = None

    def open_routes(self):
        """ROUTES button: Spots and Paths together, as two tabs in one window."""
        if getattr(self, "_routes_window", None):
            self._routes_window.lift()
        else:
            self._routes_window = RoutesWindow(self, on_close=self._routes_closed)

    def _routes_closed(self):
        self._routes_window = None

    def open_zone(self):
        """ZONE button: roam only within a radius of where you stand."""
        if getattr(self, "_zone_window", None):
            self._zone_window.lift()
        else:
            self._zone_window = ZoneWindow(self, on_close=self._zone_closed)

    def _zone_closed(self):
        self._zone_window = None

    def open_follow(self):
        """FOLLOW button: hunt within a radius of another character that moves."""
        if getattr(self, "_follow_window", None):
            self._follow_window.lift()
        else:
            self._follow_window = FollowWindow(self, on_close=self._follow_closed)

    def _follow_closed(self):
        self._follow_window = None

    def open_watch(self):
        """WATCH button: a list of players (by cid) to be warned about near you."""
        if getattr(self, "_watch_window", None):
            self._watch_window.lift()
        else:
            self._watch_window = WatchWindow(self, on_close=self._watch_closed)

    def _watch_closed(self):
        self._watch_window = None

    def toggle_instances(self):
        """MULTIBAR button: open or close the game previews sidebar."""
        if self._instances:
            self._instances.close()
        else:
            self._instances = InstancesSidebar(self, on_close=self._instances_closed)

    def _instances_closed(self):
        self._instances = None

    def _refresh(self):
        while ui_requests:  # asked for by the phone (Tk may only be used from here)
            request = ui_requests.pop(0)
            if request == "open multibar" and not self._instances:
                self.toggle_instances()
        active, clicks = clicker_state.snapshot()
        self._set("Clicker", "●  Running" if active else "●  Paused",
                  self.GREEN if active else self.RED)
        self._set("Clicks", f"{clicks:,}", self.TEXT)
        # Under the title: the character of the game you're on and how many
        # games are open (looked up once a second, not every refresh).
        self._ticks += 1
        if self._ticks % 5 == 1:
            games = len(game_windows())
            name = character_names.get(game_window.get())
            count = f"{games} game{'s' if games != 1 else ''}" if games else "no game open"
            self._subtitle.configure(text=f"{name} · {count}" if name and games else count)

        # A watched player nearby takes over the banner as a red warning.
        watched = nearby_watched.get()
        mem = target_mem.get()
        if watched:
            if len(watched) == 1:
                self._set("Target", f"⚠ {watched[0][0]} {watched[0][1]:.0f}u", self.RED)
            else:
                self._set("Target", f"⚠ {len(watched)} players near (see below)", self.RED)
        elif mem is not None:  # memory drives the target display (name, else ID)
            if mem.get("name"):
                self._set("Target", mem["name"], self.GOLD)
            elif mem.get("id"):
                self._set("Target", f"ID {mem['id']}", self.GOLD)
            else:
                self._set("Target", "none", self.DIM)
        else:  # no game in front (or its memory can't be read): just no target
            self._set("Target", "none", self.DIM)

        shot = last_screenshot_time.get()
        if shot is None:
            self._set("Screenshot", "waiting…", self.DIM)
        else:
            age = time.monotonic() - shot
            self._set("Screenshot", f"{age:.1f}s ago",
                      self.TEXT if age < 3 * SCREENSHOT_INTERVAL_SECONDS else self.RED)

        self._set("Admin", "yes" if self._admin else "no",
                  self.GREEN if self._admin else self.RED)
        expiry = license_expiry.get()
        if expiry:
            days_left = (expiry - datetime.date.today()).days
            if days_left < 0:
                print(f"LICENSE: expired on {expiry:%d %b %Y} - closing. "
                      "Start the program again to enter a new key.")
                self.quit()
                return
            self._set("License", "last day" if days_left == 0 else
                      f"{days_left} day{'s' if days_left != 1 else ''} left",
                      self.RED if days_left <= 3 else self.TEXT)
        # A tile is outlined in the accent while its feature is on.
        self._walk_button.set(active=autowalk_on.is_set())
        self._roam_button.set(active=roam_on.is_set())
        self._spam_button.set(active=spam_on.is_set())
        self._mirror_button.set(active=mirror_on.is_set())
        # Actions tile: how many of its four toggles are on.
        n_actions = sum(ev.is_set() for ev in (retaliate_on, ress_on, party_on, party_ress_on))
        self._actions_button.set(label=f"Actions · {n_actions}" if n_actions else "Actions",
                                 active=bool(n_actions))
        # Radar tile: on while its window is open, red while a watched player is near.
        self._radar_button.set(active=bool(getattr(self, "_watch_window", None)),
                               danger=bool(watched))
        self._phone_button.set(active=bool(self._phone_window))
        # AI tile: on while an agent command (Record, Train, Play...) is running.
        self._ai_button.set(label=f"AI · {ai_task.get()}" if ai_running() else "AI",
                            active=ai_running())
        # AUTO WALK and PATROL share one walker: show which one is on.
        for button, mode in ((self._geowalk_button, "explore"), (self._patrol_button, "patrol")):
            button.set(active=geowalk_on.is_set() and geowalk_mode.get() == mode)
        self._instances_button.set(active=bool(self._instances))
        self._toggle_button.configure(text="Pause" if active else "Start")
        if watched:  # a watched player nearby: list them all here (wraps to lines)
            self._status_label.configure(
                text="⚠ " + ", ".join(f"{n} {d:.0f}u" for n, d in watched), fg=self.RED)
        elif geowalk_on.is_set():
            self._status_label.configure(text=f"● {geowalk_status.get() or '…'}", fg=self.TEXT)
        else:
            self._status_label.configure(text="")

        root = self.root
        rects = [self._tab_rect() if self._tucked and not self._slide_after else
                 (root.winfo_rootx(), root.winfo_rooty(), root.winfo_width(), root.winfo_height())]
        for window in (self._names_editor, self._scan_window, self._trading_post_window,
                       self._instances, self._spam_editor, self._mirror_editor, self._phone_window,
                       getattr(self, "_routes_window", None), getattr(self, "_actions_window", None),
                       getattr(self, "_zone_window", None), getattr(self, "_watch_window", None),
                       getattr(self, "_follow_window", None), getattr(self, "_ai_window", None),
                       getattr(self, "_target_gear_window", None),
                       getattr(self, "_autopilot_window", None)):
            if window:
                rects.append(window.rect())
        overlay_rects.set(rects)
        root.after(OVERLAY_REFRESH_MS, self._refresh)

    def _set(self, name, text, color=None):
        if name == "Target" and text == "none":
            text = "No target"
        if name in self._values:  # hidden rows aren't there
            self._values[name].configure(text=text, fg=color or self.GOLD)

    def _callback_error(self, exc_type, exc, tb):
        # Ctrl+C in the terminal arrives inside a Tk callback; treat it as Quit.
        if issubclass(exc_type, KeyboardInterrupt):
            print("\nQuit by Ctrl+C.")
            self.quit()
        else:
            traceback.print_exception(exc_type, exc, tb)

    def quit(self):
        self._on_quit()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


class LicenseWindow:
    """Asks for a license key before the program starts (Royal gold style).
    Shows this PC's Machine ID to send to the seller. run() returns True once
    a valid key has been entered, False if the window was closed."""

    def __init__(self, message):
        o = Overlay  # colours and fonts
        self.ok = False
        root = self.root = tk.Tk()
        root.title("L2 Helper - License")
        root.configure(bg=o.BG)
        root.resizable(False, False)
        root.attributes("-topmost", True)
        ppp = root.winfo_fpixels("1p")

        def font(points, family=o.FONT):
            return (family, -round(points * ppp))

        tk.Label(root, text="L2 Helper", bg=o.BG, fg=o.GOLD, font=font(16, o.TITLE_FONT),
                 padx=20, pady=12).pack(anchor="w")
        tk.Frame(root, bg=o.BORDER, height=1).pack(fill="x")
        body = tk.Frame(root, bg=o.BG, padx=20, pady=14)
        body.pack(fill="both")

        tk.Label(body, text="Your Machine ID - send it to get your key:", bg=o.BG,
                 fg=o.DIM, font=font(9)).pack(anchor="w")
        row = tk.Frame(body, bg=o.BG)
        row.pack(fill="x", pady=(4, 12))
        mid = machine_id()
        mid_field = tk.Entry(row, bg=o.FIELD, fg=o.GOLD, relief="flat", font=font(12, "Consolas"),
                             readonlybackground=o.FIELD, highlightthickness=1,
                             highlightbackground=o.BUTTON_BORDER, width=16, justify="center")
        mid_field.insert(0, mid)
        mid_field.configure(state="readonly")
        mid_field.pack(side="left", ipady=4)
        self._copy_button = self._button(row, "Copy", lambda: self._copy(mid))
        self._copy_button.pack(side="left", padx=(8, 0))

        tk.Label(body, text="License key:", bg=o.BG, fg=o.DIM, font=font(9)).pack(anchor="w")
        self._key = tk.StringVar()
        entry = tk.Entry(body, textvariable=self._key, bg=o.FIELD, fg=o.TEXT,
                         insertbackground=o.GOLD, relief="flat", highlightthickness=1,
                         highlightbackground=o.BUTTON_BORDER, highlightcolor=o.GOLD,
                         font=font(11, "Consolas"), width=30)
        entry.pack(fill="x", ipady=4, pady=(4, 8))
        entry.bind("<Return>", lambda _e: self._activate())
        self._status = tk.Label(body, text=message, bg=o.BG, fg=o.DIM, font=font(9),
                                wraplength=360, justify="left", anchor="w")
        self._status.pack(fill="x", pady=(0, 10))
        buttons = tk.Frame(body, bg=o.BG)
        buttons.pack(fill="x")
        self._button(buttons, "Activate", self._activate, primary=True).pack(
            side="left", fill="x", expand=True, padx=(0, 6))
        self._button(buttons, "Quit", root.destroy).pack(side="left")

        root.update_idletasks()
        w, h = root.winfo_reqwidth(), root.winfo_reqheight()
        sw, sh = screen_size()
        root.geometry(f"+{(sw - w) // 2}+{(sh - h) // 3}")
        root.after(100, lambda: (root.focus_force(), entry.focus_set()))

    def _button(self, parent, text, command, primary=False):
        o = Overlay
        border = o.GOLD if primary else o.BUTTON_BORDER
        button = tk.Label(parent, text=text, bg=o.BG, fg=o.GOLD if primary else o.TEXT,
                          font=(o.FONT, -14), padx=14, pady=6, cursor="hand2",
                          highlightthickness=1, highlightbackground=border)
        button.bind("<Button-1>", lambda _e: command())
        button.bind("<Enter>", lambda _e: button.configure(highlightbackground=o.GOLD))
        button.bind("<Leave>", lambda _e: button.configure(highlightbackground=border))
        return button

    def _copy(self, text):
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self._copy_button.configure(text="Copied")

    def _activate(self):
        expiry, message = check_license(self._key.get().strip())
        if expiry:
            self.ok = True
            print(f"LICENSE: activated - {message}")
            self.root.destroy()
        else:
            self._status.configure(text=message, fg=Overlay.RED)

    def run(self):
        self.root.mainloop()
        return self.ok


def ensure_license():
    """True if a valid license is saved, or the user enters one now."""
    expiry, message = check_license()
    if expiry:
        print(f"LICENSE: {message}")
        return True
    print(f"LICENSE: {message}")
    return LicenseWindow(message).run()


class Tee:
    """Write printed text to the console and a log file, with timestamps
    in the file."""

    def __init__(self, console, path):
        self._console = console
        self._file = open(path, "a", encoding="utf-8", buffering=1)
        self._lock = threading.Lock()
        self._at_line_start = True

    def write(self, text):
        with self._lock:
            if self._console:
                self._console.write(text)
            for part in text.splitlines(keepends=True):
                if self._at_line_start:
                    self._file.write(time.strftime("%H:%M:%S "))
                self._file.write(part)
                self._at_line_start = part.endswith("\n")
        return len(text)

    def flush(self):
        with self._lock:
            if self._console:
                self._console.flush()
            self._file.flush()


def minimize_console():
    """Minimize the cmd window the script runs in (it keeps running in the
    taskbar). With Windows Terminal, the console handle is a stand-in owned
    by the real terminal window, so minimize that one too."""
    hwnd = ctypes.windll.kernel32.GetConsoleWindow()
    if not hwnd:
        return
    SW_MINIMIZE, GW_OWNER = 6, 4
    user32.ShowWindow(hwnd, SW_MINIMIZE)
    owner = user32.GetWindow(hwnd, GW_OWNER)
    if owner:
        user32.ShowWindow(owner, SW_MINIMIZE)


# The phone app's icon (192x192 PNG, base64).
PHONE_ICON_PNG = (
    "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"
)


# --- PHONE: control the helper and watch the characters from a phone --------
# The helper serves a small web app on your home network. Open it in the
# phone's browser (address and PIN in the overlay's PHONE window) and add it
# to the home screen. The PIN is asked once per phone; the phone then gets a
# token that stays valid until you press "New PIN".
# Pictures: Windows only lets us capture the game that's in front, so the
# phone shows that one live and the others as they last looked.

PHONE_SETTINGS_PATH = os.path.join(SCRIPT_DIR, "phone.json")
PHONE_PORT = 8765
PHONE_SHOT_WIDTH = 960  # px wide pictures of the game screen for the phone
PHONE_STREAM_FPS = 15  # game screen pictures a second while a phone watches
PHONE_PREVIEW_SECONDS = 0.5  # how often the MULTIBAR previews are pictured
PHONE_JPEG_QUALITY = 70  # 0-100: picture quality (higher = bigger, slower over Wi-Fi)
PHONE_IDLE_SECONDS = 15  # stop taking pictures this long after the phone's last visit
PHONE_MAX_PIN_TRIES = 5  # wrong PINs in a row before a 60 s lockout

phone_shots = {}  # game window -> (time.time() taken, PNG bytes): full game screen
phone_previews = {}  # game window -> (time.time() taken, PNG bytes): its live MULTIBAR preview
phone_last_seen = LatestValue()  # time.monotonic() of the phone's last request
# A random code that only this run of the helper knows, so it can tell its own
# phone server apart from another program listening on the same port.
PHONE_INSTANCE = os.urandom(16).hex()
phone_server = LatestValue()  # the running server, or None


def _load_phone_settings():
    try:
        with open(PHONE_SETTINGS_PATH, encoding="utf-8") as f:
            settings = json.load(f)
        if isinstance(settings, dict) and isinstance(settings.get("pin"), str):
            settings.setdefault("tokens", [])
            settings.setdefault("enabled", False)
            settings.setdefault("internet", False)
            return settings
    except (OSError, ValueError):
        pass
    return {"pin": _new_pin(), "tokens": [], "enabled": False}


def _new_pin():
    import secrets
    return f"{secrets.randbelow(1000000):06d}"


def save_phone_settings():
    temp_path = PHONE_SETTINGS_PATH + ".tmp"
    with open(temp_path, "w", encoding="utf-8") as f:
        json.dump(phone_settings, f, indent=1)
    os.replace(temp_path, PHONE_SETTINGS_PATH)


phone_settings = _load_phone_settings()


def new_phone_pin():
    """New PIN: phones that already logged in must enter it again."""
    phone_settings["pin"] = _new_pin()
    phone_settings["tokens"] = []
    save_phone_settings()
    print("PHONE: new PIN - phones must log in again.")


def local_addresses():
    """This PC's addresses on the home network (for the phone to open)."""
    import socket
    found = []
    try:  # the address used to reach the internet (nothing is sent)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            found.append(s.getsockname()[0])
    except OSError:
        pass
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            found.append(info[4][0])
    except OSError:
        pass
    return [a for i, a in enumerate(found) if a not in found[:i] and not a.startswith("127.")]


class _GdiplusStartupInput(ctypes.Structure):
    _fields_ = [("GdiplusVersion", ctypes.c_uint32), ("DebugEventCallback", ctypes.c_void_p),
                ("SuppressBackgroundThread", wt.BOOL), ("SuppressExternalCodecs", wt.BOOL)]


class _GUID(ctypes.Structure):
    _fields_ = [("Data1", ctypes.c_uint32), ("Data2", ctypes.c_uint16),
                ("Data3", ctypes.c_uint16), ("Data4", ctypes.c_ubyte * 8)]

    @classmethod
    def parse(cls, text):
        import uuid
        u = uuid.UUID(text)
        return cls(u.time_low, u.time_mid, u.time_hi_version, (ctypes.c_ubyte * 8)(*u.bytes[8:]))


class _EncoderParameter(ctypes.Structure):
    _fields_ = [("Guid", _GUID), ("NumberOfValues", ctypes.c_ulong),
                ("Type", ctypes.c_ulong), ("Value", ctypes.c_void_p)]


class _EncoderParameters(ctypes.Structure):
    _fields_ = [("Count", ctypes.c_uint), ("Parameter", _EncoderParameter * 1)]


_JPEG_ENCODER = _GUID.parse("557CF401-1A04-11D3-9A73-0000F81EF32E")
_ENCODER_QUALITY = _GUID.parse("1D5BE4B5-FA4A-452D-9CDD-5DB35105E7EB")
_gdiplus = None
_gdiplus_lock = threading.Lock()


def _gdiplus_dll():
    """GDI+ (Windows' own picture library), started once."""
    global _gdiplus
    if _gdiplus is None:
        dll = ctypes.WinDLL("gdiplus")
        dll.GdiplusStartup.argtypes = [ctypes.POINTER(ctypes.c_size_t),
                                       ctypes.POINTER(_GdiplusStartupInput), ctypes.c_void_p]
        dll.GdipCreateBitmapFromScan0.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                                  ctypes.c_int, ctypes.c_void_p,
                                                  ctypes.POINTER(ctypes.c_void_p)]
        dll.GdipSaveImageToStream.argtypes = [ctypes.c_void_p, ctypes.c_void_p,
                                              ctypes.POINTER(_GUID),
                                              ctypes.POINTER(_EncoderParameters)]
        dll.GdipDisposeImage.argtypes = [ctypes.c_void_p]
        token = ctypes.c_size_t()
        startup = _GdiplusStartupInput(1, None, False, False)
        if dll.GdiplusStartup(ctypes.byref(token), ctypes.byref(startup), None) != 0:
            raise OSError("GDI+ didn't start")
        ole32 = ctypes.WinDLL("ole32")
        ole32.CreateStreamOnHGlobal.argtypes = [ctypes.c_void_p, wt.BOOL, ctypes.POINTER(ctypes.c_void_p)]
        ole32.GetHGlobalFromStream.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
        kernel = ctypes.WinDLL("kernel32")
        kernel.GlobalSize.argtypes = [ctypes.c_void_p]
        kernel.GlobalSize.restype = ctypes.c_size_t
        kernel.GlobalLock.argtypes = [ctypes.c_void_p]
        kernel.GlobalLock.restype = ctypes.c_void_p
        kernel.GlobalUnlock.argtypes = [ctypes.c_void_p]
        _gdiplus = (dll, ole32, kernel)
    return _gdiplus


def encode_jpeg(width, height, bgra, quality=70):
    """Encode BGRA pixels (top row first) as a JPEG file (bytes) - much
    smaller and quicker than PNG, for sending pictures to the phone."""
    with _gdiplus_lock:
        dll, ole32, kernel = _gdiplus_dll()
        pixels = ctypes.create_string_buffer(bgra, len(bgra))
        bitmap = ctypes.c_void_p()
        if dll.GdipCreateBitmapFromScan0(width, height, width * 4, 0x22009,  # 32bppRGB
                                         pixels, ctypes.byref(bitmap)) != 0:
            raise OSError("GDI+ couldn't make the picture")
        stream = ctypes.c_void_p()
        try:
            if ole32.CreateStreamOnHGlobal(None, True, ctypes.byref(stream)) != 0:
                raise OSError("no memory stream")
            value = ctypes.c_ulong(quality)
            params = _EncoderParameters(1)
            params.Parameter[0] = _EncoderParameter(_ENCODER_QUALITY, 1, 4,  # 4 = long
                                                    ctypes.cast(ctypes.byref(value), ctypes.c_void_p))
            if dll.GdipSaveImageToStream(bitmap, stream, ctypes.byref(_JPEG_ENCODER),
                                         ctypes.byref(params)) != 0:
                raise OSError("JPEG encoding failed")
            memory = ctypes.c_void_p()
            ole32.GetHGlobalFromStream(stream, ctypes.byref(memory))
            size = kernel.GlobalSize(memory)
            address = kernel.GlobalLock(memory)
            try:
                return ctypes.string_at(address, size)
            finally:
                kernel.GlobalUnlock(memory)
        finally:
            dll.GdipDisposeImage(bitmap)
            if stream:  # IUnknown::Release is the third function of the stream
                release = ctypes.WINFUNCTYPE(ctypes.c_ulong, ctypes.c_void_p)(
                    ctypes.cast(stream, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p)))[0][2])
                release(stream)


gdi32.SetBrushOrgEx.argtypes = [wt.HDC, ctypes.c_int, ctypes.c_int, ctypes.c_void_p]


def capture_scaled(x, y, w, h, out_w, out_h):
    """A w x h screen rectangle shrunk smoothly to out_w x out_h (BGRA)."""
    screen_dc = user32.GetDC(None)
    mem_dc = gdi32.CreateCompatibleDC(screen_dc)
    bitmap = gdi32.CreateCompatibleBitmap(screen_dc, out_w, out_h)
    old = gdi32.SelectObject(mem_dc, bitmap)
    try:
        gdi32.SetStretchBltMode(mem_dc, 4)  # HALFTONE: smooth shrinking
        gdi32.SetBrushOrgEx(mem_dc, 0, 0, None)
        gdi32.StretchBlt(mem_dc, 0, 0, out_w, out_h, screen_dc, x, y, w, h,
                         SRCCOPY | CAPTUREBLT)
        header = BITMAPINFOHEADER()
        header.biSize = ctypes.sizeof(BITMAPINFOHEADER)
        header.biWidth, header.biHeight = out_w, -out_h
        header.biPlanes, header.biBitCount, header.biCompression = 1, 32, BI_RGB
        pixels = ctypes.create_string_buffer(out_w * out_h * 4)
        if not gdi32.GetDIBits(mem_dc, bitmap, 0, out_h, pixels,
                               ctypes.byref(header), DIB_RGB_COLORS):
            raise OSError("GetDIBits failed")
        return out_w, out_h, pixels.raw
    finally:
        gdi32.SelectObject(mem_dc, old)
        gdi32.DeleteObject(bitmap)
        gdi32.DeleteDC(mem_dc)
        user32.ReleaseDC(None, screen_dc)


def phone_loop(stop_event):
    """Run the phone server while it's turned on. While a phone is watching:
    stream the game in use about PHONE_STREAM_FPS times a second (the game
    in front itself, or its live MULTIBAR preview when it's in the
    background), and every PHONE_PREVIEW_SECONDS picture every MULTIBAR
    preview, so the phone sees all characters live."""
    if phone_settings.get("enabled"):
        start_phone_server()
        if phone_settings.get("internet"):
            start_tunnel()
    next_previews = next_origin_check = next_video_jpeg = 0.0
    while not stop_event.is_set():
        started = time.monotonic()
        release_stuck_phone_drag()
        release_stuck_phone_keys()
        if started >= next_origin_check:
            next_origin_check = started + 10
            check_tunnel_origin()
        seen = phone_last_seen.get()
        if not (phone_server.get() and seen and started - seen < PHONE_IDLE_SECONDS):
            stop_event.wait(0.25)
            continue
        tiles = multibar_tiles.get() or []
        front = user32.GetForegroundWindow()
        # While a phone gets H.264 video, the JPEG of the game in front is only
        # kept fresh for its MultiView tile (every 2 s), not every frame.
        video = phone_video_active()
        jpeg_due = not video or started >= next_video_jpeg
        if video and jpeg_due:
            next_video_jpeg = started + 2.0
        try:
            if not jpeg_due:
                pass
            elif front in game_windows():
                gx, gy, gw, gh = game_client_rect(front)
                out_h = max(1, round(gh * PHONE_SHOT_WIDTH / gw))
                frame = encode_jpeg(*capture_scaled(gx, gy, gw, gh, PHONE_SHOT_WIDTH, out_h),
                                    quality=PHONE_JPEG_QUALITY)
                phone_shots[front] = (time.time(), frame)
                publish_phone_frame(front, frame)
            else:
                # The game in use is in the background: grab it straight from
                # Windows with PrintWindow (works while it's behind others, so
                # no MultiView need be open). Fall back to a MultiView preview
                # tile only if that fails (e.g. the game is minimized).
                hwnd = game_hwnd()
                captured = window_picture(hwnd) if hwnd in game_windows() else None
                if captured is not None:
                    frame = encode_jpeg(*captured, quality=PHONE_JPEG_QUALITY)
                    phone_shots[hwnd] = (time.time(), frame)
                    publish_phone_frame(hwnd, frame)
                else:
                    tile = next((t for t in tiles if t[0] == game_hwnd()), None)
                    if tile:
                        frame = encode_jpeg(*capture_region(*tile[1:]), quality=PHONE_JPEG_QUALITY)
                        publish_phone_frame(tile[0], frame)
        except Exception as e:  # never let one bad picture stop the phone
            print(f"PHONE: picture failed: {e}")
        if started >= next_previews:
            next_previews = started + PHONE_PREVIEW_SECONDS
            for hwnd, x, y, w, h in tiles:
                try:
                    phone_previews[hwnd] = (time.time(), encode_jpeg(
                        *capture_region(x, y, w, h), quality=PHONE_JPEG_QUALITY))
                except Exception as e:
                    print(f"PHONE: preview failed: {e}")
        stop_event.wait(max(0.0, 1 / PHONE_STREAM_FPS - (time.monotonic() - started)))
    _phone_right_up()
    stop_tunnel()
    stop_phone_server()


_phone_frame = {"seq": 0, "game": None, "jpeg": None}
_phone_frame_ready = threading.Condition()


def publish_phone_frame(game, jpeg):
    """Hand a new frame to every phone that's streaming."""
    with _phone_frame_ready:
        _phone_frame.update(seq=_phone_frame["seq"] + 1, game=game, jpeg=jpeg)
        _phone_frame_ready.notify_all()


# --- PHONE video: H.264, the way Chrome Remote Desktop does it ----------------
# Instead of a JPEG per frame, the game screen is captured with Windows' Desktop
# Duplication (FFmpeg's ddagrab - on the graphics card, steady 60 fps, resized
# there too), encoded as H.264 on the graphics card (NVENC, else Quick Sync,
# Media Foundation, or x264 in software) and sent over a WebSocket. After each
# keyframe only what changed goes out, so it's ~2.5 Mbit/s instead of ~14. The
# phone decodes it with the browser's own video decoder (WebCodecs - https
# pages only, i.e. the internet link; on plain http it keeps the JPEG frames).
# Flow control: the phone acknowledges every frame it has shown, and no new
# frame is encoded while PHONE_VIDEO_INFLIGHT are unacknowledged - so the
# picture can't fall behind; a slow link just gets fewer frames a second.

PHONE_VIDEO_WIDTH = 960  # px wide (the height follows the game's shape)
PHONE_VIDEO_FPS = 30
PHONE_VIDEO_BITRATE = 2_500_000  # bits a second
PHONE_VIDEO_INFLIGHT = 2  # frames on their way before the next one waits
PHONE_VIDEO_GOP_SECONDS = 2  # a keyframe at least this often
PHONE_VIDEO_ACK_TIMEOUT = 6.0  # a phone that acknowledges nothing for this long is dropped
# Tried in order: (FFmpeg encoder, its pixel format, low-latency options).
PHONE_VIDEO_ENCODERS = (
    ("h264_nvenc", "yuv420p", {"preset": "p1", "tune": "ull", "zerolatency": "1", "delay": "0",
                               "rc": "cbr", "forced-idr": "1", "profile": "main"}),
    ("h264_qsv", "nv12", {"preset": "veryfast", "async_depth": "1", "look_ahead": "0",
                          "forced_idr": "1", "profile": "main"}),
    ("h264_mf", "nv12", {"scenario": "display_remoting", "hw_encoding": "1"}),
    ("libx264", "yuv420p", {"preset": "ultrafast", "tune": "zerolatency", "profile": "main"}),
)

_video = {"clients": set(), "thread": None}
_video_lock = threading.Lock()
_video_available = {}  # "ok": PyAV importable (looked up once)


def phone_video_available():
    """True if PyAV (FFmpeg) is there, so phones can get H.264 video."""
    if "ok" not in _video_available:
        try:
            import av  # noqa: F401
            import numpy  # noqa: F401
            _video_available["ok"] = True
        except Exception as e:
            print(f"PHONE: no H.264 video ({e}) - phones get JPEG frames.")
            _video_available["ok"] = False
    return _video_available["ok"]


def phone_video_active():
    with _video_lock:
        return bool(_video["clients"])


class _PhoneVideoClient:
    """One phone receiving video: what's waiting to be sent to it and which
    frames it hasn't acknowledged yet."""

    def __init__(self):
        self.lock = threading.Condition()
        self.queue = []  # [(kind "text" / "bin", data)]
        self.unacked = []  # frame numbers sent, not yet acknowledged
        self.need_key = True  # it can only start decoding at a keyframe
        self.config = None  # (codec, width, height) last told to it
        self.last_ack = time.monotonic()
        self.closed = False

    def push(self, kind, data, seq=None):
        with self.lock:
            self.queue.append((kind, data))
            if seq is not None:
                self.unacked.append(seq)
            self.lock.notify_all()

    def ack(self, seq):
        with self.lock:
            self.unacked = [s for s in self.unacked if s > seq]
            self.last_ack = time.monotonic()

    def inflight(self):
        with self.lock:
            return len(self.unacked)

    def close(self):
        with self.lock:
            self.closed = True
            self.lock.notify_all()


def phone_video_add(client):
    with _video_lock:
        _video["clients"].add(client)
        if _video["thread"] is None:
            _video["thread"] = threading.Thread(target=_phone_video_loop, name="phone-video",
                                                daemon=True)
            _video["thread"].start()


def phone_video_remove(client):
    with _video_lock:
        _video["clients"].discard(client)
    client.close()


def _video_clients_or_stop():
    """The phones receiving video; if there are none, the video thread ends
    (decided under the lock, so a phone joining right now starts a new one)."""
    with _video_lock:
        if not _video["clients"]:
            _video["thread"] = None
            return None
        return list(_video["clients"])


def _open_video_encoder(width, height):
    """The first H.264 encoder from PHONE_VIDEO_ENCODERS that works on this
    PC: (codec context, name, pixel format). Each is tried on a throwaway
    frame first - some open fine but can't encode (no such graphics card)."""
    import av
    from fractions import Fraction

    def make(name, pix_fmt, options):
        ctx = av.codec.CodecContext.create(name, "w")
        ctx.width, ctx.height, ctx.pix_fmt = width, height, pix_fmt
        ctx.time_base = Fraction(1, 1000)  # pts in milliseconds
        ctx.framerate = Fraction(PHONE_VIDEO_FPS, 1)
        ctx.bit_rate = PHONE_VIDEO_BITRATE
        ctx.gop_size = PHONE_VIDEO_FPS * PHONE_VIDEO_GOP_SECONDS
        ctx.max_b_frames = 0  # B-frames would make frames wait for later ones
        ctx.options = dict(options)
        ctx.open()
        return ctx

    errors = []
    for name, pix_fmt, options in PHONE_VIDEO_ENCODERS:
        try:
            probe = make(name, pix_fmt, options)
            frame = av.VideoFrame(width, height, pix_fmt)
            frame.pts = 0
            probe.encode(frame)
            return make(name, pix_fmt, options), name, pix_fmt
        except Exception as e:
            errors.append(f"{name}: {str(e)[:80]}")
    raise RuntimeError("no H.264 encoder works here (" + "; ".join(errors) + ")")


def _avc_codec(data):
    """The WebCodecs codec string ("avc1.4d401f") from the SPS in a keyframe,
    or None if there's no SPS in it."""
    i = 0
    while True:
        i = data.find(b"\x00\x00\x01", i)
        if i < 0 or i + 7 > len(data):
            return None
        if data[i + 3] & 0x1F == 7:  # NAL type 7 = SPS
            return "avc1." + data[i + 4:i + 7].hex()
        i += 3


class _VideoSource:
    """Frames of the game in use for the video: Desktop Duplication while it's
    in front (falling back to GDI if that can't be used for its spot on the
    screen), its MultiView preview while it's behind other windows."""

    def __init__(self):
        self.grab = self.frames = self.spot = None
        self.bad_spots = set()  # (rect, size) where ddagrab couldn't start

    def close(self):
        if self.grab is not None:
            try:
                self.grab.close()
            except Exception:
                pass
        self.grab = self.frames = self.spot = None

    @staticmethod
    def _from_bgra(captured, width, height):
        import av
        import numpy as np
        w, h, pixels = captured
        array = np.frombuffer(pixels, np.uint8).reshape(h, w, 4)
        return av.VideoFrame.from_ndarray(array, format="bgra").reformat(
            width=width, height=height, format="yuv420p")

    def frame(self, hwnd, width, height):
        import av
        if user32.GetForegroundWindow() == hwnd:
            x, y, w, h = game_client_rect(hwnd)
            spot = ((x, y, w, h), (width, height))
            if spot != self.spot and spot not in self.bad_spots:
                self.close()
                try:
                    self.grab = av.open(
                        f"ddagrab=output_idx=0:framerate={PHONE_VIDEO_FPS}:offset_x={x}:"
                        f"offset_y={y}:video_size={w}x{h}:draw_mouse=0,hwdownload,format=bgra,"
                        f"scale={width}:{height}:flags=area,format=yuv420p", format="lavfi")
                    self.frames = self.grab.decode(video=0)
                    self.spot = spot
                except Exception as e:
                    print(f"PHONE: Desktop Duplication can't capture there ({str(e)[:80]}) "
                          "- using the slower GDI capture.")
                    self.close()
                    self.bad_spots.add(spot)
            if self.frames is not None:
                try:
                    return next(self.frames)
                except Exception:
                    self.close()  # display change, lost device...: open it again next time
                    return None
            return self._from_bgra(capture_scaled(x, y, w, h, width, height), width, height)
        # In the background: ask Windows for the window itself (PrintWindow -
        # works while it's behind other windows, so no MultiView need be open).
        captured = window_picture(hwnd)
        if captured is not None:
            return self._from_bgra(captured, width, height)
        # Minimized (no live surface to grab): a MultiView preview tile if open.
        tile = next((t for t in (multibar_tiles.get() or []) if t[0] == hwnd), None)
        if tile:
            return self._from_bgra(capture_region(*tile[1:]), width, height)
        return None


def _phone_video_loop():
    """Capture, encode and hand out frames while any phone receives video."""
    from av.video.frame import PictureType
    source = _VideoSource()
    encoder, size, pix_fmt, seq = None, None, None, 0
    started = time.monotonic()
    next_frame = 0.0
    try:
        while True:
            clients = _video_clients_or_stop()
            if clients is None:
                return
            now = time.monotonic()
            for client in clients:  # a phone that went quiet (lost connection)
                if client.inflight() and now - client.last_ack > PHONE_VIDEO_ACK_TIMEOUT:
                    print("PHONE: a phone stopped acknowledging video - dropping it.")
                    phone_video_remove(client)
            clients = [c for c in clients if not c.closed]
            if not clients or any(c.inflight() >= PHONE_VIDEO_INFLIGHT for c in clients):
                time.sleep(0.004)  # wait for the phone to catch up: no frame piles up
                continue
            if now < next_frame:
                time.sleep(min(0.01, next_frame - now))
                continue
            next_frame = now + 1 / PHONE_VIDEO_FPS
            hwnd = game_hwnd()
            if hwnd not in game_windows():
                time.sleep(0.2)
                continue
            _, _, gw, gh = game_client_rect(hwnd)
            if gw <= 0 or gh <= 0:
                time.sleep(0.2)
                continue
            width = PHONE_VIDEO_WIDTH
            height = max(2, round(gh * width / gw / 2) * 2)  # even, as H.264 wants
            frame = source.frame(hwnd, width, height)
            if frame is None:
                time.sleep(0.1)
                continue
            if encoder is None or size != (width, height):
                encoder, name, pix_fmt = _open_video_encoder(width, height)
                size = (width, height)
                print(f"PHONE: video {width}x{height} at up to {PHONE_VIDEO_FPS} fps, "
                      f"encoded with {name}.")
                for client in clients:
                    client.need_key = True
            if frame.format.name != pix_fmt:
                frame = frame.reformat(format=pix_fmt)
            frame.pts = int((time.monotonic() - started) * 1000)
            if any(c.need_key for c in clients):
                frame.pict_type = PictureType.I  # a phone that just joined starts here
            for packet in encoder.encode(frame):
                data, key = bytes(packet), packet.is_keyframe
                codec = _avc_codec(data) if key else None
                if key and not codec and encoder.extradata:
                    data = bytes(encoder.extradata) + data  # put the SPS / PPS in front
                    codec = _avc_codec(data)
                seq += 1
                for client in clients:
                    if client.need_key and not key:
                        continue
                    if key:
                        client.need_key = False
                        if codec and client.config != (codec, width, height):
                            client.config = (codec, width, height)
                            client.push("text", json.dumps({"type": "config", "codec": codec,
                                                            "width": width, "height": height}))
                    client.push("bin", struct.pack(">BI", 1 if key else 0, seq) + data, seq)
    except Exception as e:
        print(f"PHONE: video stopped ({e}) - phones fall back to JPEG frames.")
        _video_available["ok"] = False  # don't offer it again this run
        with _video_lock:
            stuck = list(_video["clients"])
            _video["clients"].clear()
            _video["thread"] = None
        for client in stuck:
            client.push("text", json.dumps({"type": "error", "error": str(e)}))
            client.close()
    finally:
        source.close()

def _phone_state():
    front = user32.GetForegroundWindow()
    in_use = game_hwnd()
    now = time.time()
    games = []
    for n, hwnd in enumerate(game_windows(), 1):
        shot = phone_shots.get(hwnd)
        preview = phone_previews.get(hwnd)
        games.append({"id": int(hwnd), "name": character_names.get(hwnd) or f"Game {n}",
                      "named": hwnd in character_names,
                      "front": hwnd == front, "in_use": hwnd == in_use,
                      "shot": round(shot[0], 2) if shot else None,
                      "shot_age": round(now - shot[0]) if shot else None,
                      "preview": round(preview[0], 2) if preview else None,
                      "preview_age": round(now - preview[0]) if preview else None})
    expiry = license_expiry.get()
    status = ocr_status.get()
    settings = spam_settings.get()
    return {
        "games": games,
        "multibar_open": bool(multibar_tiles.get()),
        "target": current_target.get(),
        "ocr": status,
        "toggles": {"spam": spam_on.is_set(), "retaliate": retaliate_on.is_set(),
                    "ress": ress_on.is_set(), "party": party_on.is_set(),
                    "party_ress": party_ress_on.is_set(), "whatsapp": wa_alerts_on.is_set()},
        "spam_keys": " ".join(k for k in settings["keys"] if k),
        "interval_ms": settings["interval_ms"],
        # Everything SPAMEDIT edits, for the phone's Spam settings.
        "spam": {"keys": settings["keys"], "interval_ms": settings["interval_ms"],
                 "windows": settings.get("windows", {}),
                 "min_ms": SPAM_MIN_INTERVAL_MS, "max_ms": SPAM_MAX_INTERVAL_MS},
        "inviting": _typing_lock.locked(),
        "cp_names": cp_names.get(),  # what EDIT CP edits, for the phone's CP names
        "license_days": (expiry - datetime.date.today()).days if expiry else None,
    }


_phone_drag = {"held": False, "last": 0.0}  # right button held by a phone press-and-drag
_phone_drag_lock = threading.Lock()
PHONE_DRAG_TIMEOUT = 3.0  # release the right button if the phone goes quiet this long


def _phone_right_up():
    with _phone_drag_lock:
        if _phone_drag["held"]:
            _phone_drag["held"] = False
            send_inputs([mouse_input(MOUSEEVENTF_RIGHTUP)])


def release_stuck_phone_drag():
    """Let go of the right button if the phone stopped sending (lost
    connection mid-drag), so it never stays pressed on the PC."""
    if _phone_drag["held"] and time.monotonic() - _phone_drag["last"] > PHONE_DRAG_TIMEOUT:
        print("PHONE: no word from the phone during a drag - releasing the right button.")
        _phone_right_up()


def _phone_pointer(body):
    """Press-and-hold on the phone's game screen: "rdown" presses and holds
    the right button at x, y (0..1 across the picture), "move" moves the
    mouse by dx, dy (fractions of the picture - relative moves, which is what
    the game's camera turning reads), "rup" lets go."""
    kind = body.get("kind")
    hwnd = game_hwnd()
    if hwnd not in game_windows():
        return "No game to click in."
    gx, gy, gw, gh = game_client_rect(hwnd)
    if kind == "rdown":
        try:
            fx, fy = float(body["x"]), float(body["y"])
        except (KeyError, TypeError, ValueError):
            return "Bad press."
        if not (0 <= fx <= 1 and 0 <= fy <= 1):
            return "Bad press."
        _phone_right_up()  # a press we never heard the end of
        if user32.GetForegroundWindow() != hwnd:
            switch_to_game(hwnd)
            time.sleep(0.15)
        move_mouse(gx + min(gw - 1, round(fx * gw)), gy + min(gh - 1, round(fy * gh)))
        with _phone_drag_lock:
            send_inputs([mouse_input(MOUSEEVENTF_RIGHTDOWN)])
            _phone_drag.update(held=True, last=time.monotonic())
        return None
    if kind == "move":
        try:
            dx, dy = round(float(body["dx"]) * gw), round(float(body["dy"]) * gh)
        except (KeyError, TypeError, ValueError):
            return "Bad move."
        if _phone_drag["held"] and (dx or dy):
            _phone_drag["last"] = time.monotonic()
            send_inputs([mouse_input(MOUSEEVENTF_MOVE, max(-4000, min(4000, dx)),
                                     max(-4000, min(4000, dy)))])
        return None
    if kind == "rup":
        _phone_right_up()
        return None
    return "Bad pointer event."


def _phone_click(body):
    """A tap on the game screen in the phone app: click the same spot of the
    game being streamed (bringing it to the front first if needed). x and y
    are 0..1 across the picture; right=True for a long press."""
    try:
        fx, fy = float(body["x"]), float(body["y"])
    except (KeyError, TypeError, ValueError):
        return "Bad click."
    if not (0 <= fx <= 1 and 0 <= fy <= 1):
        return "Bad click."
    hwnd = game_hwnd()
    if hwnd not in game_windows():
        return "No game to click in."
    if user32.GetForegroundWindow() != hwnd:
        switch_to_game(hwnd)
        time.sleep(0.15)  # let it come to the front
    gx, gy, gw, gh = game_client_rect(hwnd)
    x, y = gx + min(gw - 1, round(fx * gw)), gy + min(gh - 1, round(fy * gh))
    click(x, y, right=bool(body.get("right")))
    return None


# The phone's on-screen keyboard: named keys besides 1 character and F1-F12.
PHONE_NAMED_KEYS = {"Enter": 0x0D, "Esc": 0x1B, "Tab": 0x09, "Space": 0x20, "Backspace": 0x08,
                    "Up": 0x26, "Down": 0x28, "Left": 0x25, "Right": 0x27, "Delete": 0x2E,
                    "Home": 0x24, "End": 0x23, "PageUp": 0x21, "PageDown": 0x22, "Insert": 0x2D}
PHONE_EXTENDED_KEYS = {0x26, 0x28, 0x25, 0x27, 0x2E, 0x24, 0x23, 0x21, 0x22, 0x2D}  # arrows and friends
PHONE_MODIFIERS = {"shift": 0x10, "ctrl": 0x11, "alt": 0x12}
PHONE_TEXT_MAX = 200  # characters in one chat line from the phone


def _phone_key_event(vk, up=False):
    """One key going down or up as a hardware scan code; arrows, Delete,
    Home... also need the "extended" flag, or Windows reads them as the
    number pad's keys."""
    flags = KEYEVENTF_SCANCODE | (KEYEVENTF_KEYUP if up else 0)
    if vk in PHONE_EXTENDED_KEYS:
        flags |= 0x0001  # KEYEVENTF_EXTENDEDKEY
    return keyboard_input(flags, vk=vk, scan=scan_code(vk))


def _phone_game_in_front():
    """Bring the game the phone is looking at to the front (keys only ever go
    to a game window). False if there is no game."""
    hwnd = game_hwnd()
    if hwnd not in game_windows():
        return False
    if user32.GetForegroundWindow() != hwnd:
        switch_to_game(hwnd)
        time.sleep(0.15)  # let it come to the front
    return user32.GetForegroundWindow() == hwnd


PHONE_KEY_TIMEOUT = 1.5  # a held key the phone stopped confirming is let go after this long
PHONE_KEY_MIN_HOLD = 0.04  # a key is down at least this long, so the game sees it
_phone_held = {}  # vk -> {"name", "mods": [modifier vks], "down": t, "last": t}
_phone_held_lock = threading.Lock()


def _phone_key_up(vk):
    """Let go of a key held from the phone (and the modifiers held with it,
    unless another held key still uses them)."""
    with _phone_held_lock:
        held = _phone_held.pop(vk, None)
        if not held:
            return
        wait = PHONE_KEY_MIN_HOLD - (time.monotonic() - held["down"])
        if wait > 0:
            time.sleep(wait)
        send_inputs([_phone_key_event(vk, up=True)])
        still = {m for h in _phone_held.values() for m in h["mods"]}
        for m in reversed(held["mods"]):
            if m not in still:
                time.sleep(0.01)
                send_inputs([_phone_key_event(m, up=True)])


def release_stuck_phone_keys(everything=False):
    """Let go of keys the phone held but stopped confirming (lost connection,
    app closed mid-press), so nothing stays pressed on the PC."""
    now = time.monotonic()
    with _phone_held_lock:
        stuck = [vk for vk, h in _phone_held.items()
                 if everything or now - h["last"] > PHONE_KEY_TIMEOUT]
    for vk in stuck:
        print("PHONE: a held key wasn't confirmed by the phone any more - letting it go.")
        _phone_key_up(vk)


def _phone_key(body):
    """A key on the phone's keyboard, in the game being streamed, with
    Shift / Ctrl / Alt if they were ticked. kind: "tap" (press and release),
    "down" (press and keep it held), "hold" (still held - the phone repeats
    this while the finger stays on the key), "up" (let go)."""
    kind = str(body.get("kind", "tap"))
    if kind not in ("tap", "down", "hold", "up"):
        return "Bad key event."
    name = str(body.get("key", "")).strip()
    vk = PHONE_NAMED_KEYS.get(name)
    if vk is None:
        vk = spam_key_vk(name) if name else None
    if vk is None:
        return "Unknown key."
    mods = body.get("mods") or []
    if not isinstance(mods, list) or any(m not in PHONE_MODIFIERS for m in mods):
        return "Bad modifier."
    modifiers = [PHONE_MODIFIERS[m] for m in dict.fromkeys(mods)]
    if kind == "up":  # always honoured, wherever the focus is: never leave a key down
        _phone_key_up(vk)
        return None
    if kind == "hold":
        with _phone_held_lock:
            if vk in _phone_held:
                _phone_held[vk]["last"] = time.monotonic()
                return None
        return "That key isn't held."
    if _typing_lock.locked():
        return "Still typing a line - try again in a moment."
    if not _phone_game_in_front():
        return "No game to type in."
    if kind == "down":
        _phone_key_up(vk)  # a press we never heard the end of
        with _phone_held_lock:
            already = {m for h in _phone_held.values() for m in h["mods"]}
            for m in modifiers:
                if m not in already:
                    send_inputs([_phone_key_event(m)])
                    time.sleep(0.01)
            send_inputs([_phone_key_event(vk)])
            now = time.monotonic()
            _phone_held[vk] = {"name": name, "mods": modifiers, "down": now, "last": now}
        print(f"PHONE: holding {'+'.join([m.title() for m in dict.fromkeys(mods)] + [name])}")
        return None
    events = ([_phone_key_event(m) for m in modifiers] + [_phone_key_event(vk)]
              + [_phone_key_event(vk, up=True)]
              + [_phone_key_event(m, up=True) for m in reversed(modifiers)])
    for event in events:  # one at a time, so a game polling the keyboard sees each
        send_inputs([event])
        time.sleep(0.02)
    print(f"PHONE: key {'+'.join([m.title() for m in dict.fromkeys(mods)] + [name])}")
    return None


def _phone_text(body):
    """The phone's chat line: in the game being streamed, Enter (open the
    chat), the text, Enter (send it). Typed in the background so the phone
    gets its answer at once."""
    text = " ".join(str(body.get("text", "")).split())[:PHONE_TEXT_MAX]
    if not text:
        return "Nothing to type."
    if game_hwnd() not in game_windows():
        return "No game to type in."
    if not _typing_lock.acquire(blocking=False):
        return "Still typing the previous line."

    def run():
        try:
            if not _phone_game_in_front():
                print("PHONE: the game didn't come to the front - the chat line wasn't typed.")
                return
            wait_for_keys_released()
            press_key(VK_RETURN)
            time.sleep(INVITE_CHAT_OPEN_DELAY_SECONDS)
            type_text(text)
            press_key(VK_RETURN)
            print(f"PHONE: typed a chat line ({len(text)} characters).")
        finally:
            _typing_lock.release()

    threading.Thread(target=run, name="phone-text", daemon=True).start()
    return None


def _phone_spam_settings(body):
    """The phone's Spam settings: the same as SPAMEDIT - the Spam keys, the
    time between keys, and each character's keys for "Other windows".
    Nothing is saved if anything can't be used; the error says what."""
    current = spam_settings.get()
    keys = body.get("keys", current["keys"])
    if not isinstance(keys, list) or len(keys) > SPAM_SLOTS:
        return "Bad keys."
    keys = [str(k).strip() for k in keys] + [""] * (SPAM_SLOTS - len(keys))
    bad = [k for k in keys if k and spam_key_vk(k) is None]
    if bad:
        return f"Can't press {', '.join(bad)} - use 1 character or F1-F12."
    keys = [k.upper() if len(k) > 1 else k for k in keys]
    try:
        interval = int(body.get("interval_ms", current["interval_ms"]))
    except (TypeError, ValueError):
        return "The time between keys must be a number."
    if not SPAM_MIN_INTERVAL_MS <= interval <= SPAM_MAX_INTERVAL_MS:
        return f"Time between keys: {SPAM_MIN_INTERVAL_MS}-{SPAM_MAX_INTERVAL_MS} ms."
    windows = dict(current.get("windows", {}))
    sent = body.get("windows", {})
    if not isinstance(sent, dict):
        return "Bad windows."
    for name, entry in sent.items():
        if not isinstance(entry, dict):
            return "Bad windows."
        text = str(entry.get("keys", "")).strip()[:100]
        if not parse_key_list(text)[1]:
            return f"{name}: can't press all of \"{text}\" - use e.g. 1234567890 or 1 2 F1."
        windows[str(name)[:40]] = {"on": bool(entry.get("on")), "keys": text}
    settings = {"keys": keys, "interval_ms": interval, "windows": windows}
    spam_settings.set(settings)
    try:
        save_spam_settings(settings)
    except OSError as e:
        return f"Couldn't save: {e}"
    ticked = [n for n, w in windows.items() if w["on"]]
    print(f"PHONE: spam settings - keys {' '.join(k for k in keys if k) or 'none'}, "
          f"every {interval} ms; other windows: {', '.join(ticked) or 'none'}.")
    return None


def _phone_cp_names(body):
    """The phone's CP names: the same as EDIT CP - one name per position,
    "" for an empty position (Invite CP skips it)."""
    names = body.get("names")
    if not isinstance(names, list) or len(names) > CP_NAME_SLOTS:
        return "Bad names."
    names = [" ".join(str(n).split())[:40] for n in names] + [""] * (CP_NAME_SLOTS - len(names))
    cp_names.set(names)
    try:
        save_names(CP_NAMES_PATH, names)
    except OSError as e:
        return f"Couldn't save: {e}"
    filled = [f"{i + 1}={n}" for i, n in enumerate(names) if n]
    print(f"PHONE: CP names - {', '.join(filled) or 'none'}.")
    return None


def _phone_action(action, game=None, body=None):
    """What the phone's buttons do - the same as the overlay's."""
    if action == "switch":
        hwnd = next((h for h in game_windows() if int(h) == game), None)
        if not hwnd:
            return "That game isn't open any more."
        switch_to_game(hwnd)
        return None
    if action == "multibar":
        ui_requests.append("open multibar")
        return None
    if action == "click":
        return _phone_click(body or {})
    if action == "pointer":
        return _phone_pointer(body or {})
    if action == "key":
        return _phone_key(body or {})
    if action == "text":
        return _phone_text(body or {})
    if action == "spam_settings":
        return _phone_spam_settings(body or {})
    if action == "cp_names":
        return _phone_cp_names(body or {})
    actions ={"spam": spam, "retaliate": retaliate, "ress": auto_ress,
               "party": auto_party, "party_ress": party_ress, "whatsapp": wa_alerts,
               "invite_cp": invite_cp}
    if action not in actions:
        return "Unknown button."
    print(f"PHONE: {action}")
    actions[action]()
    return None


def _make_phone_handler():
    import http.server
    import secrets
    from urllib.parse import urlparse, parse_qs

    tries = {"wrong": 0, "locked_until": 0.0}
    icon = base64.b64decode("".join(PHONE_ICON_PNG))
    manifest = json.dumps({
        "name": "L2 Helper", "short_name": "L2 Helper", "start_url": "/",
        "display": "standalone", "background_color": "#0e0f11", "theme_color": "#0e0f11",
        "icons": [{"src": "/icon.png", "sizes": "192x192", "type": "image/png"}],
    }).encode()

    class Handler(http.server.BaseHTTPRequestHandler):
        server_version = "L2Helper"

        def log_message(self, *args):
            pass  # keep the console quiet

        def _send(self, code, body, kind="application/json", cache=False):
            if isinstance(body, (dict, list)):
                body = json.dumps(body).encode()
            elif isinstance(body, str):
                body = body.encode()
            self.send_response(code)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "max-age=86400" if cache else "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _authorized(self, query):
            token = self.headers.get("X-Token") or (query.get("t") or [""])[0]
            ok = bool(token) and any(hmac.compare_digest(token, t)
                                     for t in phone_settings["tokens"])
            if ok:
                phone_last_seen.set(time.monotonic())
            return ok

        def _body(self):
            try:
                length = min(int(self.headers.get("Content-Length") or 0), 4096)
                return json.loads(self.rfile.read(length) or b"{}")
            except ValueError:
                return {}

        def do_GET(self):
            url = urlparse(self.path)
            query = parse_qs(url.query)
            if url.path in ("/", "/index.html"):
                return self._send(200, PHONE_APP_HTML, "text/html; charset=utf-8")
            if url.path == "/manifest.json":
                return self._send(200, manifest, "application/manifest+json", cache=True)
            if url.path in ("/icon.png", "/favicon.ico"):
                return self._send(200, icon, "image/png", cache=True)
            if url.path == "/api/instance" and self.client_address[0] != "127.0.0.1" \
                    and self.client_address[0] not in local_addresses():
                return self._send(404, {"error": "not found"})  # only for the helper itself
            if url.path == "/api/instance":
                return self._send(200, PHONE_INSTANCE, "text/plain")
            if not self._authorized(query):
                return self._send(401, {"error": "login"})
            if url.path == "/api/state":
                return self._send(200, _phone_state())
            if url.path == "/api/frame.jpg":
                return self._frame(parse_qs(url.query))
            if url.path == "/api/video":
                return self._video_socket()
            if url.path == "/api/stream.mjpg":
                return self._stream()
            m = re.fullmatch(r"/api/(shot|preview)/(\d+)\.jpg", url.path)
            if m:
                pictures = phone_shots if m.group(1) == "shot" else phone_previews
                shot = next((s for h, s in list(pictures.items()) if int(h) == int(m.group(2))), None)
                if not shot:
                    return self._send(404, {"error": "no picture yet"})
                return self._send(200, shot[1], "image/jpeg")
            return self._send(404, {"error": "not found"})

        def _frame(self, query):
            """The game screen one frame at a time, pulled by the phone: it asks
            for a frame newer than the one it has (?after=N), shows it, and
            only then asks for the next. Only one frame is ever on its way, so
            the picture can't fall behind on a slow connection - a slow link
            just gets fewer frames a second, never a growing delay. Waits up
            to 2 s for a new frame; 204 if none came."""
            try:
                after = int((query.get("after") or ["-1"])[0])
            except ValueError:
                after = -1
            try:
                import socket
                self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass
            with _phone_frame_ready:
                _phone_frame_ready.wait_for(
                    lambda: _phone_frame["seq"] != after and _phone_frame["jpeg"], timeout=2)
                seq, jpeg = _phone_frame["seq"], _phone_frame["jpeg"]
            phone_last_seen.set(time.monotonic())  # keep the pictures coming
            if not jpeg or seq == after:
                self.send_response(204)
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Content-Length", str(len(jpeg)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Frame-Seq", str(seq))
            self.end_headers()
            self.wfile.write(jpeg)

        def _video_socket(self):
            """GET /api/video as a WebSocket: the game screen as H.264 (see
            _phone_video_loop). Out: a JSON config message before the first
            keyframe, then one binary message per frame (1 byte keyframe flag,
            4 bytes frame number, the H.264 data). In: 4-byte frame numbers,
            the phone's acknowledgements."""
            key = self.headers.get("Sec-WebSocket-Key")
            if self.headers.get("Upgrade", "").lower() != "websocket" or not key:
                return self._send(400, {"error": "WebSocket only."})
            if not phone_video_available():
                return self._send(501, {"error": "No video encoder - use JPEG frames."})
            server = phone_server.get()
            accept = base64.b64encode(hashlib.sha1(
                (key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode()).digest()).decode()
            self.close_connection = True
            self.wfile.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"
                              "Connection: Upgrade\r\nSec-WebSocket-Accept: " + accept
                              + "\r\n\r\n").encode())
            self.wfile.flush()
            try:
                import socket
                self.connection.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass
            client = _PhoneVideoClient()
            write_lock = threading.Lock()

            def send(opcode, payload):
                n = len(payload)
                head = bytes([0x80 | opcode]) + (
                    bytes([n]) if n < 126 else
                    bytes([126]) + struct.pack(">H", n) if n < 65536 else
                    bytes([127]) + struct.pack(">Q", n))
                with write_lock:
                    self.wfile.write(head + payload)
                    self.wfile.flush()

            def read_exact(n):
                data = self.rfile.read(n)
                if len(data) < n:
                    raise ConnectionError("closed")
                return data

            def reader():
                try:
                    while not client.closed:
                        b0, b1 = read_exact(2)
                        opcode, n = b0 & 0x0F, b1 & 0x7F
                        if n == 126:
                            n = struct.unpack(">H", read_exact(2))[0]
                        elif n == 127:
                            n = struct.unpack(">Q", read_exact(8))[0]
                        if n > 1 << 16:
                            break  # the phone only ever sends tiny messages
                        mask = read_exact(4) if b1 & 0x80 else b"\0\0\0\0"
                        data = bytes(c ^ mask[i % 4] for i, c in enumerate(read_exact(n)))
                        if opcode == 8:  # close
                            break
                        if opcode == 9:  # ping
                            send(0xA, data)
                        elif opcode in (1, 2) and len(data) >= 4:
                            client.ack(struct.unpack(">I", data[:4])[0])
                            phone_last_seen.set(time.monotonic())
                except (OSError, ValueError, ConnectionError):
                    pass
                finally:
                    phone_video_remove(client)

            threading.Thread(target=reader, name="phone-video-in", daemon=True).start()
            phone_video_add(client)
            print(f"PHONE: H.264 video to {self.client_address[0]}.")
            try:
                while not client.closed and phone_server.get() is server:
                    with client.lock:
                        client.lock.wait_for(lambda: client.queue or client.closed, timeout=1)
                        items, client.queue = client.queue, []
                    for kind, data in items:
                        send(1 if kind == "text" else 2,
                             data.encode() if kind == "text" else data)
                    phone_last_seen.set(time.monotonic())
            except (OSError, ConnectionError):
                pass
            finally:
                phone_video_remove(client)
                try:
                    send(8, b"")
                except (OSError, ConnectionError):
                    pass

        def _stream(self):
            """The game screen as a live MJPEG stream: an endless series of
            JPEG frames that the phone's <img> shows as they arrive."""
            server = phone_server.get()
            self.send_response(200)
            self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=frame")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            seq = -1
            try:
                while phone_server.get() is server:
                    with _phone_frame_ready:
                        _phone_frame_ready.wait_for(lambda: _phone_frame["seq"] != seq, timeout=2)
                        seq, jpeg = _phone_frame["seq"], _phone_frame["jpeg"]
                    phone_last_seen.set(time.monotonic())  # keep the pictures coming
                    if not jpeg:
                        continue
                    self.wfile.write(b"--frame\r\nContent-Type: image/jpeg\r\nContent-Length: "
                                     + str(len(jpeg)).encode() + b"\r\n\r\n" + jpeg + b"\r\n")
                    self.wfile.flush()
            except (ConnectionError, OSError):
                pass  # the phone went away

        def do_POST(self):
            url = urlparse(self.path)
            body = self._body()
            if url.path == "/api/login":
                now = time.monotonic()
                if now < tries["locked_until"]:
                    wait = max(1, round((tries["locked_until"] - now) / 60))
                    return self._send(429, {"error": f"Too many wrong PINs - try again in {wait} min."})
                if hmac.compare_digest(str(body.get("pin", "")).strip(), phone_settings["pin"]):
                    tries["wrong"] = tries["locks"] = 0
                    token = secrets.token_hex(16)
                    phone_settings["tokens"] = (phone_settings["tokens"] + [token])[-10:]
                    save_phone_settings()
                    print(f"PHONE: a phone logged in from {self.client_address[0]}.")
                    return self._send(200, {"token": token})
                tries["wrong"] += 1
                if tries["wrong"] >= PHONE_MAX_PIN_TRIES:
                    # Each lockout in a row lasts twice as long (1 min, 2, 4 ... up to
                    # 1 hour), so guessing the PIN from the internet takes years.
                    tries["locks"] = tries.get("locks", 0) + 1
                    wait = min(3600, 60 * 2 ** (tries["locks"] - 1))
                    tries["wrong"], tries["locked_until"] = 0, now + wait
                    print(f"PHONE: too many wrong PINs - logins locked for {wait // 60} min.")
                return self._send(403, {"error": "Wrong PIN."})
            if not self._authorized(parse_qs(url.query)):
                return self._send(401, {"error": "login"})
            if url.path == "/api/action":
                game = body.get("game")
                error = _phone_action(str(body.get("action", "")),
                                      int(game) if isinstance(game, (int, str)) and str(game).isdigit() else None,
                                      body)
                return self._send(400 if error else 200, {"error": error} if error else _phone_state())
            return self._send(404, {"error": "not found"})

    return Handler


def start_phone_server():
    """Turn the phone server on (and remember that for the next start)."""
    if phone_server.get():
        return True
    import http.server
    try:
        server = http.server.ThreadingHTTPServer(("0.0.0.0", PHONE_PORT), _make_phone_handler())
    except OSError as e:
        print(f"PHONE: can't start on port {PHONE_PORT}: {e}")
        return False
    server.daemon_threads = True
    threading.Thread(target=server.serve_forever, name="phone-server", daemon=True).start()
    phone_server.set(server)
    if not phone_settings.get("enabled"):
        phone_settings["enabled"] = True
        save_phone_settings()
    print(f"PHONE: on - open http://{(local_addresses() or ['this-pc'])[0]}:{PHONE_PORT} "
          f"on your phone (PIN {phone_settings['pin']}).")
    if phone_video_available():
        print("PHONE: H.264 video ready (used over the https internet link).")
    return True


def stop_phone_server(remember=False):
    server = phone_server.get()
    if server:
        phone_server.set(None)
        server.shutdown()
        server.server_close()
        print("PHONE: off.")
    if remember and phone_settings.get("enabled"):
        phone_settings["enabled"] = False
        save_phone_settings()


# --- PHONE over the internet: a Cloudflare quick tunnel -----------------------
# cloudflared.exe (Cloudflare's free tunnel program, shipped next to the
# helper) gives the phone server a random https://....trycloudflare.com link
# that works from anywhere - no account and no router settings. The link is
# new every time the tunnel starts; the PHONE window shows it.

CLOUDFLARED_PATHS = [os.path.join(SCRIPT_DIR, "cloudflared.exe"),
                     os.path.join(SCRIPT_DIR, "tools", "cloudflared", "cloudflared.exe")]
tunnel_url = LatestValue()  # the current https link, or None
tunnel_status = LatestValue()  # "off", "starting", "on", or why it failed
tunnel_status.set("off")
_tunnel = {"process": None}
_tunnel_job = None


def cloudflared_path():
    return next((p for p in CLOUDFLARED_PATHS if os.path.isfile(p)), None)


def _helper_answers(base):
    """True if `base` (http://host:port) is really this helper's phone server:
    another program can listen on the same port for one address (e.g. a test
    web server on 127.0.0.1:8765), and the tunnel must never publish that."""
    import urllib.request
    try:
        with urllib.request.urlopen(base + "/api/instance", timeout=2) as resp:
            return resp.read().decode() == PHONE_INSTANCE
    except (OSError, ValueError):
        return False


def tunnel_origin():
    """The address the tunnel should forward to: the first one where this
    helper's server (not another program) answers, or None."""
    for host in ["127.0.0.1"] + local_addresses():
        base = f"http://{host}:{PHONE_PORT}"
        if _helper_answers(base):
            return base
    return None


def _kill_with_helper(process):
    """Put the process in a Windows job that's closed when the helper ends,
    however it ends - so cloudflared never keeps running on its own."""
    global _tunnel_job
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateJobObjectW.restype = wt.HANDLE
    k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wt.LPCWSTR]
    k32.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
    k32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]

    class IO_COUNTERS(ctypes.Structure):
        _fields_ = [(n, ctypes.c_ulonglong) for n in (
            "ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
            "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

    class BASIC_LIMITS(ctypes.Structure):
        _fields_ = [("PerProcessUserTimeLimit", ctypes.c_longlong),
                    ("PerJobUserTimeLimit", ctypes.c_longlong), ("LimitFlags", wt.DWORD),
                    ("MinimumWorkingSetSize", ctypes.c_size_t),
                    ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", wt.DWORD),
                    ("Affinity", ctypes.c_size_t), ("PriorityClass", wt.DWORD),
                    ("SchedulingClass", wt.DWORD)]

    class EXTENDED_LIMITS(ctypes.Structure):
        _fields_ = [("BasicLimitInformation", BASIC_LIMITS), ("IoInfo", IO_COUNTERS),
                    ("ProcessMemoryLimit", ctypes.c_size_t), ("JobMemoryLimit", ctypes.c_size_t),
                    ("PeakProcessMemoryUsed", ctypes.c_size_t),
                    ("PeakJobMemoryUsed", ctypes.c_size_t)]

    if _tunnel_job is None:
        job = k32.CreateJobObjectW(None, None)
        limits = EXTENDED_LIMITS()
        limits.BasicLimitInformation.LimitFlags = 0x2000  # KILL_ON_JOB_CLOSE
        k32.SetInformationJobObject(job, 9, ctypes.byref(limits), ctypes.sizeof(limits))
        _tunnel_job = job
    k32.AssignProcessToJobObject(_tunnel_job, int(process._handle))


def start_tunnel():
    """Internet on: start the phone server (if needed) and the tunnel."""
    if _tunnel["process"] and _tunnel["process"].poll() is None:
        return True
    exe = cloudflared_path()
    if not exe:
        tunnel_status.set("cloudflared.exe is missing")
        print("PHONE: cloudflared.exe isn't next to the helper - internet access can't start.")
        return False
    if not start_phone_server():
        tunnel_status.set("the phone server didn't start")
        return False
    origin = tunnel_origin()
    if not origin:
        tunnel_status.set(f"port {PHONE_PORT} is used by another program")
        print(f"PHONE: internet access NOT started - another program answers on port "
              f"{PHONE_PORT}, and the tunnel would publish it instead of the helper.")
        return False
    import subprocess
    tunnel_url.set(None)
    tunnel_status.set("starting")
    _tunnel["origin"] = origin
    try:
        process = subprocess.Popen(
            [exe, "tunnel", "--no-autoupdate", "--url", origin],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, stdin=subprocess.DEVNULL,
            creationflags=0x08000000)  # CREATE_NO_WINDOW
    except OSError as e:
        tunnel_status.set(f"couldn't start ({e})")
        return False
    try:
        _kill_with_helper(process)
    except OSError:
        pass
    _tunnel["process"] = process
    threading.Thread(target=_read_tunnel_output, args=(process,), name="tunnel", daemon=True).start()
    if not phone_settings.get("internet"):
        phone_settings["internet"] = True
        save_phone_settings()
    print("PHONE: starting internet access (Cloudflare tunnel)...")
    return True


TUNNEL_RETRY_SECONDS = (10, 30, 60)  # waits before trying again after the tunnel stops


def _read_tunnel_output(process):
    """cloudflared prints its link (and its problems) to stderr. If it stops
    on its own (a network hiccup, Cloudflare busy...), try again after a
    while - unless Internet was turned off meanwhile."""
    errors = []
    for raw in process.stderr:
        line = raw.decode("utf-8", "replace").strip()
        m = re.search(r"https://[a-z0-9-]+\.trycloudflare\.com", line)
        if m and tunnel_url.get() != m.group(0):
            tunnel_url.set(m.group(0))
            tunnel_status.set("on")
            _tunnel["failures"] = 0
            print(f"PHONE: internet link {m.group(0)}")
            # The link changes every start: send it to your own private
            # WhatsApp chat (never the group), so you just tap it. The PIN
            # is not sent - the link alone doesn't get anyone in.
            notify_whatsapp(f"L2 Helper phone link: {m.group(0)}", private=True)
        elif " ERR " in line or " FTL " in line:
            errors.append(re.sub(r"^\S+\s+", "", line)[:200])
            if tunnel_status.get() == "starting":
                tunnel_status.set("starting (retrying)")
    if _tunnel["process"] is process:  # it stopped by itself, not by stop_tunnel()
        _tunnel["process"] = None
        tunnel_url.set(None)
        failures = _tunnel.get("failures", 0)
        _tunnel["failures"] = failures + 1
        wait = TUNNEL_RETRY_SECONDS[min(failures, len(TUNNEL_RETRY_SECONDS) - 1)]
        reason = errors[-1] if errors else f"cloudflared exited (code {process.wait()})"
        print(f"PHONE: the internet tunnel stopped: {reason} - trying again in {wait} s.")
        tunnel_status.set(f"stopped - trying again in {wait} s")

        def retry():
            if phone_settings.get("internet") and not _tunnel["process"] and phone_server.get():
                start_tunnel()

        timer = threading.Timer(wait, retry)
        timer.daemon = True
        timer.start()


def check_tunnel_origin():
    """While the tunnel runs: make sure it still reaches this helper (and not
    another program that started on the same port); close it if not."""
    origin = _tunnel.get("origin")
    if _tunnel["process"] and origin and not _helper_answers(origin):
        print(f"PHONE: {origin} isn't answered by the helper any more - closing internet access.")
        stop_tunnel()
        tunnel_status.set(f"closed - port {PHONE_PORT} is used by another program")


def stop_tunnel(remember=False):
    process = _tunnel["process"]
    _tunnel["process"] = None
    tunnel_url.set(None)
    tunnel_status.set("off")
    if process and process.poll() is None:
        process.terminate()
        print("PHONE: internet access off.")
    if remember and phone_settings.get("internet"):
        phone_settings["internet"] = False
        save_phone_settings()


class PhoneWindow:
    """PHONE window: turn the phone server on or off, and see the address
    and PIN to use on the phone."""

    def __init__(self, overlay, on_close):
        self._overlay, self._on_close = overlay, on_close
        top = self.window = tk.Toplevel(overlay.root)
        top.title("Phone")
        top.overrideredirect(True)
        top.attributes("-topmost", True)
        top.attributes("-alpha", OVERLAY_ALPHA)
        top.configure(bg=overlay.BG, highlightthickness=1,
                      highlightbackground=overlay.BORDER, highlightcolor=overlay.BORDER)
        top.bind("<Escape>", lambda _e: self.close())
        self._o = ScaledTheme(overlay, layout_value("phone", OVERLAY_SCALE))
        self._build()
        self._grip = ResizeGrip(top, self._o, lambda: self._o.scale, self._rescale,
                                "phone", OVERLAY_SCALE_RANGE, step=0.05, proportional=True)
        root = overlay.root
        top.geometry(f"+{root.winfo_rootx() + root.winfo_width() + 8}+{root.winfo_rooty()}")
        self._poll()

    def _rescale(self, scale):
        self._o.scale = scale
        for child in self.window.winfo_children():
            if child is not self._grip.widget:
                child.destroy()
        self._build()
        self._grip.restyle(self._o)

    def _build(self):
        o, top = self._o, self.window
        o._header(top, "Phone", self.close)
        body = tk.Frame(top, bg=o.BG, padx=o._px(12), pady=o._px(8))
        body.pack(fill="x")
        panel = tk.Frame(body, bg=o.FIELD, padx=o._px(12), pady=o._px(8),
                         highlightthickness=1, highlightbackground=o.FIELD_BORDER)
        panel.pack(fill="x")
        panel.columnconfigure(1, weight=1)
        self._values = {}
        for row, name in enumerate(("Status", "Open", "Internet", "PIN", "Phone")):
            tk.Label(panel, text=name, bg=o.FIELD, fg=o.LABEL, font=o._font(9)).grid(
                row=row, column=0, sticky="nw", pady=o._px(1), padx=(0, o._px(10)))
            value = tk.Label(panel, text="—", bg=o.FIELD, fg=o.GOLD, anchor="e", justify="right",
                             font=o._font(12 if name == "PIN" else 9, bold=name == "PIN"))
            value.grid(row=row, column=1, sticky="e", pady=o._px(1))
            self._values[name] = value
        tk.Label(body, text="Same Wi-Fi: use the Open address. Anywhere else: turn Internet on "
                            "and use its https link (it changes each time the helper starts).",
                 bg=o.BG, fg=o.DIM, font=o._font(8), wraplength=o._px(250),
                 justify="left").pack(anchor="w", pady=(o._px(6), 0))
        buttons = tk.Frame(top, bg=o.BG, padx=o._px(12))
        buttons.pack(fill="x", pady=(o._px(6), o._px(4)))
        gap = o._px(4)
        self._power = o._button(buttons, "", self._toggle_server, primary=True)
        self._power.pack(side="left", fill="x", expand=True, padx=(0, gap))
        o._button(buttons, "New PIN", new_phone_pin).pack(side="left", fill="x", expand=True)
        internet = tk.Frame(top, bg=o.BG, padx=o._px(12))
        internet.pack(fill="x", pady=(0, o._px(4)))
        self._internet = o._button(internet, "", self._toggle_internet)
        self._internet.pack(side="left", fill="x", expand=True, padx=(0, gap))
        o._button(internet, "Copy link", self._copy_link).pack(side="left", fill="x", expand=True)
        done = tk.Frame(top, bg=o.BG, padx=o._px(12))
        done.pack(fill="x", pady=(0, o._px(10)))
        o._button(done, "Done", self.close).pack(fill="x")

    def _toggle_server(self):
        if phone_server.get():
            stop_tunnel()
            stop_phone_server(remember=True)
        else:
            start_phone_server()

    def _toggle_internet(self):
        if _tunnel["process"]:
            stop_tunnel(remember=True)
        else:
            start_tunnel()

    def _copy_link(self):
        """Copy the internet link (or the home address) to the clipboard."""
        link = tunnel_url.get() or next(
            (f"http://{a}:{PHONE_PORT}" for a in local_addresses()), "")
        if link:
            self.window.clipboard_clear()
            self.window.clipboard_append(link)
            print(f"PHONE: copied {link}")

    def _poll(self):
        o = self._o
        on = bool(phone_server.get())
        addresses = local_addresses()
        self._values["Status"].configure(text="on" if on else "off", fg=o.GREEN if on else o.RED)
        self._values["Open"].configure(
            text="\n".join(f"http://{a}:{PHONE_PORT}" for a in addresses) if on else "—")
        status, link = tunnel_status.get(), tunnel_url.get()
        self._values["Internet"].configure(
            text=link or status, fg=o.GREEN if link else o.RED if status not in ("off", "starting") else o.DIM)
        self._internet.configure(text="Internet off" if _tunnel["process"] else "Internet on")
        self._values["PIN"].configure(text=phone_settings["pin"])
        seen = phone_last_seen.get()
        if seen and time.monotonic() - seen < 5:
            self._values["Phone"].configure(text="connected", fg=o.GREEN)
        else:
            self._values["Phone"].configure(text="not connected", fg=o.DIM)
        self._power.configure(text="Turn off" if on else "Turn on")
        self._after = self.window.after(500, self._poll)

    def lift(self):
        self.window.lift()

    def rect(self):
        w = self.window
        return (w.winfo_rootx(), w.winfo_rooty(), w.winfo_width(), w.winfo_height())

    def close(self):
        self.window.after_cancel(self._after)
        self.window.destroy()
        self._on_close()


PHONE_APP_HTML = r"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#0e0f11">
<meta name="mobile-web-app-capable" content="yes">
<link rel="manifest" href="/manifest.json">
<link rel="icon" href="/icon.png">
<title>L2 Helper</title>
<style>
  :root { --bg:#0e0f11; --card:#16171a; --edge:#24262b; --text:#e8e8ea; --soft:#b4b7bf;
          --muted:#6f727b; --accent:#d08a4e; --green:#6fbf73; --red:#d9695a; }
  * { box-sizing:border-box; -webkit-tap-highlight-color:transparent; }
  html, body { margin:0; background:var(--bg); color:var(--text);
               font:15px/1.4 "Segoe UI", Roboto, system-ui, sans-serif; }
  body { padding:10px 12px calc(20px + env(safe-area-inset-bottom)); max-width:900px; margin:0 auto; }
  header { display:flex; align-items:center; gap:10px; padding:2px 0 10px; }
  header img { width:30px; height:30px; border-radius:50%; }
  header h1 { font-size:17px; margin:0; font-weight:700; letter-spacing:.5px; flex:1; }
  .dot { width:9px; height:9px; border-radius:50%; background:var(--muted); display:inline-block; flex:none; }
  .dot.on { background:var(--green); } .dot.off { background:var(--red); } .dot.cu { background:var(--accent); }
  .small { color:var(--muted); font-size:12px; }
  .card { background:var(--card); border:1px solid var(--edge); border-radius:12px; padding:12px; margin-bottom:12px; }
  .label { color:var(--muted); font-size:11px; text-transform:uppercase; letter-spacing:1.2px; margin:0 2px 8px; }
  .screen { position:relative; background:#0b0c0e; border:1px solid var(--edge); border-radius:12px;
            overflow:hidden; aspect-ratio:16/9; margin-bottom:8px; display:flex; align-items:center; justify-content:center; }
  .screen img, .screen canvas { width:100%; height:100%; object-fit:contain; display:block;
                -webkit-user-select:none; user-select:none; -webkit-touch-callout:none; pointer-events:none; }
  .screen { touch-action:none; -webkit-user-select:none; user-select:none; }
  .tap { position:absolute; width:34px; height:34px; margin:-17px 0 0 -17px; border-radius:50%;
         border:2px solid var(--accent); pointer-events:none; animation:tap .45s ease-out forwards; }
  .tap.right { border-color:#7fb0ff; }
  .tap.hold { animation:none; transform:scale(1.1); opacity:.9; border-width:3px; }
  .fs { position:absolute; top:8px; right:8px; z-index:3; width:38px; height:38px; padding:0; border-radius:9px;
        background:rgba(0,0,0,.55); border:1px solid rgba(255,255,255,.18); color:#fff; font-size:20px; line-height:1; }
  body.full { overflow:hidden; }
  body.full .screen { position:fixed; inset:0; z-index:10; margin:0; border:none; border-radius:0;
                      aspect-ratio:auto; width:100vw; height:100vh; background:#000; }
  body.full.kbopen .screen { height:calc(100vh - var(--kbh, 0px)); }
  body.full .badge { top:12px; left:12px; }
  .fs.kbb { right:52px; font-size:17px; }
  .fs.kbb.on { background:var(--accent); color:#1b1006; border-color:var(--accent); }
  #kb { display:none; background:var(--card); border:1px solid var(--edge); border-radius:12px;
        padding:8px; margin-bottom:12px; -webkit-user-select:none; user-select:none; }
  body.kbopen #kb { display:block; }
  body.full #kb { position:fixed; left:0; right:0; bottom:0; z-index:12; margin:0; border-radius:12px 12px 0 0;
                  background:rgba(14,15,17,.86); border-bottom:none; padding:6px 8px calc(6px + env(safe-area-inset-bottom)); }
  body.full.kbopen .screen { bottom:var(--kbh, 0px); height:auto; }
  body.full #kb .row { gap:4px; margin-bottom:3px; }
  body.full #kb .k { padding:5px 0; font-size:12px; border-radius:6px; }
  body.full #kb .chat { margin-top:3px; }
  body.full #kb .chat input, body.full #kb .chat button { padding:4px 10px; }
  #kb .row { display:flex; gap:5px; margin-bottom:5px; }
  #kb .row:last-child { margin-bottom:0; }
  #kb .k { flex:1 1 0; min-width:0; padding:9px 0; font-size:14px; font-weight:600; border-radius:8px;
           background:#1d1f23; border:1px solid var(--edge); color:var(--text); text-align:center; }
  #kb .k.w15 { flex-grow:1.5; } #kb .k.w2 { flex-grow:2; } #kb .k.w4 { flex-grow:4; }
  #kb .k.dim { color:var(--soft); font-weight:400; font-size:13px; }
  #kb .k.on { background:rgba(208,138,78,.22); border-color:var(--accent); color:#f3c9a3; }
  #kb .k.hit { background:var(--accent); color:#1b1006; }
  #kb .page { display:none; } #kb .page.show { display:block; }
  #kb .chat { display:flex; gap:6px; margin-top:6px; }
  #kb .chat input { flex:1; min-width:0; font:inherit; color:var(--text); background:#0b0c0e;
                    border:1px solid var(--edge); border-radius:8px; padding:8px 10px; }
  #kb .chat button { padding:8px 14px; background:var(--accent); color:#1b1006; border:none; }
  @keyframes tap { from { transform:scale(.4); opacity:1; } to { transform:scale(1.4); opacity:0; } }
  .screen .none { color:var(--muted); font-size:13px; padding:0 20px; text-align:center; }
  .badge { position:absolute; top:8px; left:8px; font-size:11px; font-weight:700; letter-spacing:.8px;
           padding:3px 7px; border-radius:6px; background:rgba(0,0,0,.65); color:var(--soft); }
  .badge.live { background:var(--accent); color:#1b1006; }
  .under { display:flex; align-items:center; gap:8px; margin:0 2px 12px; }
  .under .name { font-weight:700; }
  .under .target { margin-left:auto; color:#f3c9a3; font-weight:600; text-align:right; }
  .grid { display:grid; grid-template-columns:1fr 1fr; gap:8px; }
  button { font:inherit; color:var(--text); background:#1d1f23; border:1px solid var(--edge);
           border-radius:10px; padding:12px 8px; font-weight:600; }
  button:active { transform:scale(.98); }
  button.on { background:rgba(208,138,78,.16); border-color:var(--accent); color:#f3c9a3; }
  button .state { display:block; font-size:11px; font-weight:400; color:var(--muted); margin-top:2px; }
  button.on .state { color:var(--accent); }
  .wide { grid-column:1 / -1; }
  .bar { display:grid; grid-template-columns:repeat(2, 1fr); gap:8px; }
  @media (min-width:600px) { .bar { grid-template-columns:repeat(3, 1fr); } }
  .tile { background:var(--card); border:1px solid var(--edge); border-radius:10px; overflow:hidden; }
  .tile.cur { border-color:var(--accent); }
  .tile .pic { position:relative; aspect-ratio:16/9; background:#0b0c0e; display:flex; align-items:center; justify-content:center; }
  .tile .pic img { width:100%; height:100%; object-fit:cover; display:block; }
  .tile .pic .none { color:var(--muted); font-size:11px; padding:0 8px; text-align:center; }
  .tile .cap { display:flex; align-items:center; gap:6px; padding:7px 9px; font-size:13px; }
  .tile .cap .name { flex:1; font-weight:600; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
  .head { display:flex; align-items:center; justify-content:space-between; gap:8px; }
  .mini { padding:7px 14px; font-size:13px; border-radius:8px; }
  .sub { color:var(--muted); font-size:12px; margin:12px 0 6px; }
  .keys { display:grid; grid-template-columns:repeat(5, 1fr); gap:6px; }
  .field { font:inherit; color:var(--text); background:#0b0c0e; border:1px solid var(--edge); border-radius:8px;
           padding:9px 6px; text-align:center; width:100%; min-width:0; }
  .field.bad { border-color:var(--red); color:var(--red); }
  .wrow { display:grid; grid-template-columns:28px 1fr 1.3fr; align-items:center; gap:8px; margin-bottom:6px; }
  .cprow { display:grid; grid-template-columns:22px 1fr; align-items:center; gap:8px; margin-bottom:6px; }
  .cprow span { color:var(--accent); font-weight:600; }
  .cprow .field { text-align:left; padding-left:10px; }
  .wrow input[type=checkbox] { width:22px; height:22px; accent-color:var(--accent); }
  .wrow .field { text-align:left; }
  .wrow.off { opacity:.45; }
  #spamSummary { margin-top:6px; }
  #mbclosed { display:none; }
  #login { display:none; margin-top:40px; text-align:center; }
  #login input { font:inherit; font-size:26px; letter-spacing:8px; text-align:center; width:200px;
                 background:var(--card); color:var(--text); border:1px solid var(--edge); border-radius:10px; padding:10px; }
  #login button { margin-top:14px; width:200px; background:var(--accent); color:#1b1006; border:none; }
  #msg { color:var(--red); min-height:20px; margin-top:10px; font-size:13px; }
  #app { display:none; }
  #toast { position:fixed; left:50%; bottom:22px; transform:translateX(-50%); background:#2a1d14; color:#f3c9a3;
           border:1px solid var(--accent); padding:8px 14px; border-radius:10px; font-size:13px; display:none; z-index:5; }
</style></head>
<body>
<header><img src="/icon.png" alt=""><h1>L2 Helper</h1><span class="small" id="lic"></span><span class="dot" id="conn"></span></header>

<div id="login">
  <div class="label">Enter the PIN shown in L2 Helper → Phone</div>
  <input id="pin" inputmode="numeric" maxlength="6" autocomplete="one-time-code"><br>
  <button id="loginBtn">Connect</button>
  <div id="msg"></div>
</div>

<div id="app">
  <div class="screen" id="screen"><span class="none">Waiting for the game screen…</span><span class="badge" id="sbadge" style="display:none"></span><button class="fs kbb" id="kbbtn" title="Keyboard">⌨</button><button class="fs" id="fsbtn" title="Full screen">⛶</button></div>
  <div id="kb">
    <div class="page show" data-page="game">
      <div class="row"><button class="k dim">F1</button><button class="k dim">F2</button><button class="k dim">F3</button><button class="k dim">F4</button><button class="k dim">F5</button><button class="k dim">F6</button></div>
      <div class="row"><button class="k dim">F7</button><button class="k dim">F8</button><button class="k dim">F9</button><button class="k dim">F10</button><button class="k dim">F11</button><button class="k dim">F12</button></div>
      <div class="row"><button class="k">1</button><button class="k">2</button><button class="k">3</button><button class="k">4</button><button class="k">5</button><button class="k">6</button><button class="k">7</button><button class="k">8</button><button class="k">9</button><button class="k">0</button></div>
      <div class="row"><button class="k dim w15" data-key="Esc">Esc</button><button class="k dim w15" data-key="Tab">Tab</button><button class="k" data-key="Up">↑</button><button class="k dim w15" data-key="Backspace">⌫</button><button class="k dim w15" data-key="Enter">Enter</button></div>
      <div class="row"><button class="k" data-key="Left">←</button><button class="k" data-key="Down">↓</button><button class="k" data-key="Right">→</button><button class="k dim w4" data-key="Space">Space</button></div>
    </div>
    <div class="page" data-page="abc">
      <div class="row"><button class="k">q</button><button class="k">w</button><button class="k">e</button><button class="k">r</button><button class="k">t</button><button class="k">y</button><button class="k">u</button><button class="k">i</button><button class="k">o</button><button class="k">p</button></div>
      <div class="row" style="padding:0 4%"><button class="k">a</button><button class="k">s</button><button class="k">d</button><button class="k">f</button><button class="k">g</button><button class="k">h</button><button class="k">j</button><button class="k">k</button><button class="k">l</button></div>
      <div class="row"><button class="k">z</button><button class="k">x</button><button class="k">c</button><button class="k">v</button><button class="k">b</button><button class="k">n</button><button class="k">m</button><button class="k dim w15" data-key="Backspace">⌫</button></div>
      <div class="row"><button class="k dim w15" data-key="Esc">Esc</button><button class="k dim w4" data-key="Space">Space</button><button class="k dim w15" data-key="Enter">Enter</button></div>
    </div>
    <div class="row" style="margin-top:5px"><button class="k dim mod" data-mod="shift">Shift</button><button class="k dim mod" data-mod="ctrl">Ctrl</button><button class="k dim mod" data-mod="alt">Alt</button><button class="k dim" id="kbpage">ABC</button><button class="k dim" id="kbhide">Hide</button></div>
    <div class="chat"><input id="kbtext" maxlength="200" placeholder="Chat line - sent with Enter" enterkeyhint="send"><button id="kbsend">Send</button></div>
  </div>
  <div class="under"><span class="dot cu"></span><span class="name" id="sname">—</span><span class="target" id="target"></span></div>

  <div class="card">
    <div class="grid">
      <button data-act="spam">Spam<span class="state"></span></button>
      <button data-act="retaliate">Retaliate<span class="state"></span></button>
      <button data-act="ress">A. Ress<span class="state"></span></button>
      <button data-act="party">A. Party<span class="state"></span></button>
      <button data-act="party_ress" class="wide">P. Ress<span class="state"></span></button>
      <button data-act="whatsapp" class="wide">WhatsApp<span class="state"></span></button>
      <button data-act="invite_cp" class="wide">Invite CP<span class="state"></span></button>
    </div>
    <div class="small" id="spaminfo" style="margin-top:8px"></div>
  </div>

  <div class="card" id="spamcard">
    <div class="head"><div class="label" style="margin:0">Spam settings</div><button class="mini" id="spamEditBtn">Edit</button></div>
    <div class="small" id="spamSummary"></div>
    <div id="spamForm" style="display:none">
      <div class="sub">Keys, pressed in this order (1 character or F1-F12, empty = skipped)</div>
      <div class="keys" id="sKeys"></div>
      <div class="sub">Time between keys (ms)</div>
      <div style="display:flex; align-items:center; gap:10px">
        <input class="field" id="sInt" inputmode="numeric" style="width:90px"><span class="small" id="sRate"></span>
      </div>
      <div class="sub">Other windows (while Spam is on) - each ticked character gets its own keys, in the background, minimized or in front</div>
      <div id="sWins"></div>
      <div class="grid" style="margin-top:12px">
        <button id="sSave" style="background:var(--accent); color:#1b1006; border:none">Save</button>
        <button id="sCancel">Cancel</button>
      </div>
    </div>
  </div>

  <div class="card" id="cpcard">
    <div class="head"><div class="label" style="margin:0">CP names</div><button class="mini" id="cpEditBtn">Edit</button></div>
    <div class="small" id="cpSummary"></div>
    <div id="cpForm" style="display:none">
      <div class="sub">One name per position - Invite CP types /invite for each, empty positions are skipped</div>
      <div id="cpNames"></div>
      <div class="grid" style="margin-top:12px">
        <button id="cpSave" style="background:var(--accent); color:#1b1006; border:none">Save</button>
        <button id="cpCancel">Cancel</button>
      </div>
    </div>
  </div>

  <div class="small" style="margin:-6px 2px 12px">Tap = click · hold = right button (move your finger to turn the camera)</div>
  <div class="label">MultiView — tap a character to switch to it</div>
  <div class="card" id="mbclosed">
    <div class="small" style="margin-bottom:8px">MultiView is closed on the PC, so the other characters can't be shown live.</div>
    <button data-act="multibar" class="wide" style="width:100%">Open MultiView on the PC</button>
  </div>
  <div class="bar" id="bar"></div>
</div>
<div id="toast"></div>

<script>
const $ = s => document.querySelector(s);
let token = localStorage.getItem("l2h-token") || "";
const loaded = {};  // picture key -> time on screen

function toast(text) {
  const t = $("#toast"); t.textContent = text; t.style.display = "block";
  clearTimeout(toast.timer); toast.timer = setTimeout(() => t.style.display = "none", 2200);
}
function showLogin(message) {
  $("#app").style.display = "none"; $("#login").style.display = "block";
  $("#msg").textContent = message || "";
}
async function api(path, body) {
  const options = body ? {method: "POST", body: JSON.stringify(body)} : {};
  options.headers = {"X-Token": token, "Content-Type": "application/json"};
  const r = await fetch(path, options);
  if (r.status === 401) { token = ""; localStorage.removeItem("l2h-token"); showLogin(); throw new Error("login"); }
  const data = await r.json();
  if (!r.ok) throw new Error(data.error || "Error");
  return data;
}
$("#loginBtn").onclick = async () => {
  try {
    const r = await fetch("/api/login", {method: "POST", body: JSON.stringify({pin: $("#pin").value})});
    const data = await r.json();
    if (!r.ok) return showLogin(data.error);
    token = data.token; localStorage.setItem("l2h-token", token);
    $("#login").style.display = "none"; refresh();
  } catch (e) { showLogin("Can't reach L2 Helper."); }
};
$("#pin").addEventListener("keydown", e => { if (e.key === "Enter") $("#loginBtn").click(); });

async function act(body, message) {
  try { render(await api("/api/action", body)); if (message) toast(message); }
  catch (e) { if (e.message !== "login") toast(e.message); }
}
document.querySelectorAll("button[data-act]").forEach(b => b.onclick = () =>
  act({action: b.dataset.act}, b.dataset.act === "multibar" ? "Opening MultiView on the PC…" : ""));

function age(s) {
  if (s == null) return "";
  if (s < 60) return s + " s ago";
  if (s < 3600) return Math.round(s / 60) + " min ago";
  return Math.round(s / 3600) + " h ago";
}
// Swap a picture in only once the new one has loaded (no flicker).
function setPicture(box, key, url, stamp) {
  if (!stamp || loaded[key] === stamp) return;
  loaded[key] = stamp;
  const next = new Image();
  next.onload = () => {
    let img = box.querySelector("img");
    if (!img) { img = document.createElement("img"); box.prepend(img); box.querySelector(".none")?.remove(); }
    img.src = next.src;
  };
  next.src = `${url}?t=${encodeURIComponent(token)}&v=${stamp}`;
}
function render(st) {
  lastState = st; spamSummary(st); cpSummary(st);
  $("#app").style.display = "block"; $("#login").style.display = "none";
  // The big screen: the game in use.
  const cur = st.games.find(g => g.in_use) || st.games.find(g => g.front) || st.games[0];
  $("#sname").textContent = cur ? cur.name : "No Lineage II windows open";
  $("#target").textContent = st.target ? "⌖ " + st.target : "";
  const badge = $("#sbadge");
  // The big screen is a live stream (see startStream); the badge says whether
  // the PC is sending it from the game itself or from its Multibar preview.
  if (cur) {
    startStream();
    const live = cur.front || (cur.preview && cur.preview_age <= 3);
    badge.textContent = live ? "LIVE" : (cur.shot ? age(cur.shot_age) : "");
    badge.className = "badge" + (live ? " live" : "");
    badge.style.display = badge.textContent ? "block" : "none";
  } else badge.style.display = "none";
  const words = {spam: "spamming", retaliate: "watching", ress: "accepting", party: "accepting",
                 party_ress: "watching the party", whatsapp: "alerting on death"};
  for (const [k, on] of Object.entries(st.toggles)) {
    const b = document.querySelector(`button[data-act="${k}"]`);
    b.classList.toggle("on", on);
    b.querySelector(".state").textContent = on ? "on · " + words[k] : "off";
  }
  const inv = document.querySelector('button[data-act="invite_cp"]');
  inv.classList.toggle("on", st.inviting);
  inv.querySelector(".state").textContent = st.inviting ? "typing invites…" : "types /invite for every CP name";
  $("#spaminfo").textContent = `Spam keys: ${st.spam_keys || "none"} · every ${st.interval_ms} ms`;
  $("#lic").textContent = st.license_days != null ? st.license_days + " days" : "";

  // Multibar: every character, live.
  $("#mbclosed").style.display = st.multibar_open ? "none" : "block";
  const bar = $("#bar"), ids = st.games.map(g => String(g.id));
  [...bar.children].forEach(c => { if (!ids.includes(c.dataset.id)) c.remove(); });
  for (const g of st.games) {
    let el = bar.querySelector(`[data-id="${g.id}"]`);
    if (!el) {
      el = document.createElement("div"); el.className = "tile"; el.dataset.id = g.id;
      el.innerHTML = '<div class="pic"><span class="none">No picture yet</span><span class="badge" style="display:none"></span></div>' +
                     '<div class="cap"><span class="dot"></span><span class="name"></span></div>';
      el.onclick = () => act({action: "switch", game: g.id}, "Switched to " + (el.querySelector(".name").textContent));
      bar.appendChild(el);
    }
    el.classList.toggle("cur", !!g.in_use);
    el.querySelector(".name").textContent = g.name;
    el.querySelector(".cap .dot").className = "dot" + (g.in_use ? " cu" : "");
    const pic = el.querySelector(".pic"), b = pic.querySelector(".badge");
    if (g.preview && g.preview_age <= 3) {  // live from Multibar
      setPicture(pic, "tile-" + g.id, `/api/preview/${g.id}.jpg`, g.preview);
      b.style.display = "none";
    } else if (g.shot) {  // Multibar closed: its last full picture
      setPicture(pic, "tile-" + g.id, `/api/shot/${g.id}.jpg`, g.shot);
      b.textContent = age(g.shot_age); b.className = "badge"; b.style.display = "block";
    }
  }
}
// Spam settings: the same as SpamEdit on the PC. The form is filled when it
// opens (so the 0.7 s refresh never overwrites what you're typing) and only
// saved when you press Save.
let lastState = null;
const KEY_OK = /^(?:[^\s]|[Ff](?:[1-9]|1[0-2]))$/;
function keyListOk(text) {
  return text.trim().split(/[\s,;]+/).filter(Boolean).every(tok =>
    /^[Ff](?:[1-9]|1[0-2])$/.test(tok) || !/^[Ff]\d/.test(tok));
}
function spamSummary(st) {
  if (!st.spam) return;
  const keys = st.spam.keys.filter(Boolean).join(" ") || "none";
  const others = Object.entries(st.spam.windows).filter(([, w]) => w.on).map(([n, w]) => `${n} (${w.keys})`);
  $("#spamSummary").textContent = `Keys ${keys} · every ${st.spam.interval_ms} ms` +
    (others.length ? ` · other windows: ${others.join(", ")}` : "");
}
function fillSpamForm() {
  const st = lastState; if (!st || !st.spam) return;
  const keys = $("#sKeys"); keys.innerHTML = "";
  st.spam.keys.forEach(k => {
    const input = document.createElement("input");
    input.className = "field"; input.maxLength = 3; input.value = k;
    input.oninput = () => input.classList.toggle("bad", !!input.value.trim() && !KEY_OK.test(input.value.trim()));
    keys.appendChild(input);
  });
  const int = $("#sInt"); int.value = st.spam.interval_ms;
  int.oninput = () => {
    const v = parseInt(int.value, 10), ok = v >= st.spam.min_ms && v <= st.spam.max_ms;
    int.classList.toggle("bad", !ok);
    $("#sRate").textContent = ok ? `= ${Math.round(10000 / v) / 10} keys a second` : `${st.spam.min_ms}-${st.spam.max_ms} ms`;
  };
  int.oninput();
  const wins = $("#sWins"); wins.innerHTML = "";
  if (!st.games.length) wins.innerHTML = '<div class="small">No Lineage II windows open.</div>';
  st.games.forEach(g => {
    const saved = st.spam.windows[g.name] || {on: false, keys: "1234567890"};
    const row = document.createElement("div");
    row.className = "wrow" + (g.named ? "" : " off");
    row.innerHTML = '<input type="checkbox"><span></span><input class="field">';
    const [check, label, input] = row.children;
    label.textContent = g.named ? g.name : g.name + " (name not read yet)";
    check.checked = !!saved.on; input.value = saved.keys;
    check.disabled = input.disabled = !g.named;
    row.dataset.name = g.named ? g.name : "";
    input.oninput = () => input.classList.toggle("bad", !keyListOk(input.value));
    wins.appendChild(row);
  });
}
function openSpamForm(open) {
  if (open) fillSpamForm();
  $("#spamForm").style.display = open ? "block" : "none";
  $("#spamEditBtn").style.display = open ? "none" : "";
}
$("#spamEditBtn").onclick = () => openSpamForm(true);
$("#sCancel").onclick = () => openSpamForm(false);
$("#sSave").onclick = async () => {
  if (document.querySelector("#spamForm .field.bad")) return toast("Fix the red fields first");
  const windows = {};
  document.querySelectorAll("#sWins .wrow").forEach(row => {
    if (!row.dataset.name) return;
    windows[row.dataset.name] = {on: row.children[0].checked, keys: row.children[2].value.trim()};
  });
  const body = {action: "spam_settings",
                keys: [...document.querySelectorAll("#sKeys .field")].map(i => i.value.trim()),
                interval_ms: parseInt($("#sInt").value, 10), windows: windows};
  try { render(await api("/api/action", body)); openSpamForm(false); toast("Spam settings saved"); }
  catch (e) { if (e.message !== "login") toast(e.message); }
};
// CP names: the same as Edit CP on the PC, filled when the form opens and
// saved when you press Save.
function cpSummary(st) {
  if (!st.cp_names) return;
  const filled = st.cp_names.map((n, i) => n && `${i + 1}. ${n}`).filter(Boolean);
  $("#cpSummary").textContent = filled.join(" · ") || "No names yet";
}
function openCpForm(open) {
  if (open) {
    const box = $("#cpNames"); box.innerHTML = "";
    (lastState?.cp_names || []).forEach((n, i) => {
      const row = document.createElement("div");
      row.className = "cprow";
      row.innerHTML = '<span></span><input class="field" maxlength="40" autocapitalize="off" autocomplete="off" spellcheck="false">';
      row.children[0].textContent = i + 1; row.children[1].value = n;
      box.appendChild(row);
    });
  }
  $("#cpForm").style.display = open ? "block" : "none";
  $("#cpEditBtn").style.display = open ? "none" : "";
}
$("#cpEditBtn").onclick = () => openCpForm(true);
$("#cpCancel").onclick = () => openCpForm(false);
$("#cpSave").onclick = async () => {
  const names = [...document.querySelectorAll("#cpNames .field")].map(i => i.value.trim());
  try { render(await api("/api/action", {action: "cp_names", names: names})); openCpForm(false); toast("CP names saved"); }
  catch (e) { if (e.message !== "login") toast(e.message); }
};
// The game screen: an MJPEG stream - the PC keeps sending frames over one
// connection and the <img> shows each as it arrives.
// The game screen, pulled one frame at a time: ask for a newer frame, show
// it, then ask again. Only one frame is ever on its way, so the picture never
// falls behind - on a slow connection it just updates less often.
let streamGen = 0;
// H.264 video, decoded by the browser (WebCodecs): only on https pages (the
// internet link). Falls back to the JPEG frames if it isn't there or fails.
let videoOk = window.isSecureContext && "VideoDecoder" in window && "WebSocket" in window;
let videoFails = 0;
function startVideo(box, gen) {
  const cv = document.createElement("canvas");
  cv.className = "stream"; cv.width = 16; cv.height = 9;
  box.prepend(cv);
  const ctx = cv.getContext("2d");
  const ws = new WebSocket(`${location.protocol === "https:" ? "wss:" : "ws:"}//${location.host}/api/video?t=${encodeURIComponent(token)}`);
  ws.binaryType = "arraybuffer";
  let dec = null, gotKey = false, shown = false, ended = false;
  const ackBuf = new ArrayBuffer(4), ackView = new DataView(ackBuf);
  function ack(seq) { ackView.setUint32(0, seq); if (ws.readyState === 1) ws.send(ackBuf); }
  function stop() {
    ended = true;
    try { ws.close(); } catch (e) {}
    try { if (dec && dec.state !== "closed") dec.close(); } catch (e) {}
  }
  cv._stop = stop;
  function fail() {
    if (ended) return;
    stop();
    if (gen !== streamGen) return;
    cv.remove();
    if (!shown && ++videoFails >= 3) videoOk = false;  // never worked: JPEG from now on
    setTimeout(startStream, shown ? 500 : 1000);
  }
  ws.onmessage = ev => {
    if (gen !== streamGen) { stop(); return; }
    if (typeof ev.data === "string") {
      const m = JSON.parse(ev.data);
      if (m.type === "error") { videoOk = false; fail(); return; }
      if (m.type !== "config") return;
      if (!dec) dec = new VideoDecoder({
        output: f => {
          ctx.drawImage(f, 0, 0, cv.width, cv.height);
          const seq = f.timestamp; f.close(); ack(seq);
          if (!shown) { shown = true; videoFails = 0; box.querySelector(".none")?.remove(); }
        },
        error: () => fail(),
      });
      try { dec.configure({codec: m.codec, codedWidth: m.width, codedHeight: m.height, optimizeForLatency: true}); }
      catch (e) { videoOk = false; fail(); return; }
      cv.width = m.width; cv.height = m.height; gotKey = false;
      return;
    }
    const v = new DataView(ev.data), key = v.getUint8(0) === 1, seq = v.getUint32(1);
    if (key) gotKey = true;
    if (!dec || dec.state !== "configured" || !gotKey) { ack(seq); return; }
    try { dec.decode(new EncodedVideoChunk({type: key ? "key" : "delta", timestamp: seq, data: new Uint8Array(ev.data, 5)})); }
    catch (e) { ack(seq); fail(); }
  };
  ws.onerror = ws.onclose = () => fail();
}
function startStream() {
  const box = $("#screen");
  if (box.querySelector(".stream") || document.hidden || !token) return;
  if (videoOk) { startVideo(box, ++streamGen); return; }
  const img = document.createElement("img");
  img.className = "stream";
  box.prepend(img);
  const gen = ++streamGen;
  let seq = -1, shown = null;
  (async function pull() {
    while (gen === streamGen && img.isConnected) {
      try {
        const r = await fetch(`/api/frame.jpg?after=${seq}`, {headers: {"X-Token": token}, cache: "no-store"});
        if (r.status === 401) { token = ""; localStorage.removeItem("l2h-token"); showLogin(); break; }
        if (r.status === 204) continue;  // no new frame yet (the game isn't changing)
        if (!r.ok) throw new Error("frame " + r.status);
        seq = Number(r.headers.get("X-Frame-Seq"));
        const url = URL.createObjectURL(await r.blob());
        await new Promise(done => { img.onload = img.onerror = done; img.src = url; });
        if (shown) URL.revokeObjectURL(shown);
        shown = url;
        box.querySelector(".none")?.remove();
      } catch (e) {
        await new Promise(done => setTimeout(done, 1500));  // lost the PC: try again shortly
      }
    }
    if (shown) URL.revokeObjectURL(shown);
  })();
}
// The game screen on the phone works like the PC's mouse:
//  - tap: left click on that spot;
//  - press and hold (HOLD_MS): the right button goes down there and stays
//    down; moving the finger then moves the mouse (turns the camera);
//    lifting the finger lets go. Hold without moving = a right click.
(function () {
  const HOLD_MS = 350, SLOP = 12;
  const box = $("#screen");
  let down = null, holding = false, holdTimer = 0, pending = [], move = {dx: 0, dy: 0}, flushTimer = 0, ring = null;

  // Where the picture really is inside the box (it's letterboxed to fit).
  function picture() {
    const img = box.querySelector(".stream");
    const nw = img ? (img.naturalWidth || (img.tagName === "CANVAS" && img.width > 16 ? img.width : 0)) : 0;
    const nh = img ? (img.naturalHeight || (img.tagName === "CANVAS" ? img.height : 0)) : 0;
    if (!nw || !nh) return null;
    const r = img.getBoundingClientRect();
    const scale = Math.min(r.width / nw, r.height / nh);
    const w = nw * scale, h = nh * scale;
    return {left: r.left + (r.width - w) / 2, top: r.top + (r.height - h) / 2, w: w, h: h};
  }
  function showRing(x, y, cls, keep) {
    const b = box.getBoundingClientRect(), el = document.createElement("div");
    el.className = "tap " + cls;
    el.style.left = (x - b.left) + "px"; el.style.top = (y - b.top) + "px";
    box.appendChild(el);
    if (!keep) setTimeout(() => el.remove(), 500);
    return el;
  }
  function send(body) {
    const p = api("/api/action", Object.assign({action: "pointer"}, body))
      .catch(err => { if (err.message !== "login") toast(err.message); });
    pending.push(p);
    p.finally(() => { pending = pending.filter(q => q !== p); });
    return p;
  }
  // Finger moves are added up and sent about 30 times a second.
  function flush() {
    flushTimer = 0;
    if (!holding || (!move.dx && !move.dy)) return;
    send({kind: "move", dx: move.dx, dy: move.dy});
    move = {dx: 0, dy: 0};
  }
  function startHold() {
    holdTimer = 0;
    const pic = picture();
    if (!down || !pic) return;
    const x = (down.x - pic.left) / pic.w, y = (down.y - pic.top) / pic.h;
    if (x < 0 || x > 1 || y < 0 || y > 1) return;
    holding = true; down.pic = pic; down.lastX = down.x; down.lastY = down.y;
    if (navigator.vibrate) navigator.vibrate(15);
    ring = showRing(down.x, down.y, "right hold", true);
    down.sent = send({kind: "rdown", x: x, y: y});
  }
  function finish(e) {
    clearTimeout(holdTimer); holdTimer = 0;
    if (holding) {
      holding = false;
      clearTimeout(flushTimer); flushTimer = 0;
      const last = move; move = {dx: 0, dy: 0};
      const sent = down.sent;
      // The right button goes up only after the press and every move arrived.
      sent.then(() => {
        if (last.dx || last.dy) send({kind: "move", dx: last.dx, dy: last.dy});
        return Promise.all(pending.slice());
      }).then(() => send({kind: "rup"}));
      if (ring) { ring.remove(); ring = null; }
    } else if (down && e && !down.moved) {
      const pic = picture();
      if (!pic) { down = null; return toast("No game picture yet"); }
      const x = (e.clientX - pic.left) / pic.w, y = (e.clientY - pic.top) / pic.h;
      if (x >= 0 && x <= 1 && y >= 0 && y <= 1) {
        showRing(e.clientX, e.clientY, "", false);
        api("/api/action", {action: "click", x: x, y: y})
          .catch(err => { if (err.message !== "login") toast(err.message); });
      }
    }
    down = null;
  }

  box.addEventListener("contextmenu", e => e.preventDefault());
  box.addEventListener("pointerdown", e => {
    if (e.target.closest(".fs")) return;
    down = {x: e.clientX, y: e.clientY, moved: false};
    try { box.setPointerCapture(e.pointerId); } catch (err) {}
    holdTimer = setTimeout(startHold, HOLD_MS);
  });
  box.addEventListener("pointermove", e => {
    if (!down) return;
    if (holding) {
      e.preventDefault();
      move.dx += (e.clientX - down.lastX) / down.pic.w;
      move.dy += (e.clientY - down.lastY) / down.pic.h;
      down.lastX = e.clientX; down.lastY = e.clientY;
      if (ring) { const b = box.getBoundingClientRect(); ring.style.left = (e.clientX - b.left) + "px"; ring.style.top = (e.clientY - b.top) + "px"; }
      if (!flushTimer) flushTimer = setTimeout(flush, 33);
    } else if (Math.hypot(e.clientX - down.x, e.clientY - down.y) > SLOP) {
      down.moved = true;  // a swipe before the hold started: not a click
      clearTimeout(holdTimer); holdTimer = 0;
    }
  });
  box.addEventListener("pointerup", e => finish(e));
  box.addEventListener("pointercancel", () => finish(null));
})();
// The on-screen keyboard: each key is pressed in the game being streamed.
// Shift / Ctrl / Alt stay lit for the next key only (tap again to cancel).
(function () {
  const kb = $("#kb"), mods = new Set();
  function sizeKb() {  // in full screen the game picture ends where the keyboard starts
    document.body.style.setProperty("--kbh", document.body.classList.contains("kbopen") ? kb.offsetHeight + "px" : "0px");
  }
  function showKb(on) {
    document.body.classList.toggle("kbopen", on);
    $("#kbbtn").classList.toggle("on", on);
    try { localStorage.setItem("l2h-kb", on ? "1" : ""); } catch (e) {}
    sizeKb();
  }
  function setMods() {
    kb.querySelectorAll(".mod").forEach(b => b.classList.toggle("on", mods.has(b.dataset.mod)));
  }
  $("#kbbtn").addEventListener("click", e => { e.stopPropagation(); showKb(!document.body.classList.contains("kbopen")); });
  $("#kbhide").addEventListener("click", () => showKb(false));
  $("#kbpage").addEventListener("click", () => {
    const abc = kb.querySelector('[data-page="game"]').classList.contains("show");
    kb.querySelector('[data-page="game"]').classList.toggle("show", !abc);
    kb.querySelector('[data-page="abc"]').classList.toggle("show", abc);
    $("#kbpage").textContent = abc ? "F / 123" : "ABC";
    sizeKb();
  });
  kb.querySelectorAll(".mod").forEach(b => b.addEventListener("click", () => {
    mods.has(b.dataset.mod) ? mods.delete(b.dataset.mod) : mods.add(b.dataset.mod); setMods();
  }));
  // A key stays held on the PC for as long as the finger stays on it: "down"
  // on touch, "hold" every 400 ms while it's there (if those stop - lost
  // connection - the PC lets go by itself), "up" when the finger lifts. Each
  // key's messages are sent one after another, so "up" never overtakes "down".
  kb.querySelectorAll(".page .k").forEach(b => {
    const key = b.dataset.key || b.textContent.trim();
    let chain = Promise.resolve(), timer = 0, held = false;
    function send(kind, extra) {
      const body = Object.assign({action: "key", kind: kind, key: key}, extra || {});
      chain = chain.then(() => api("/api/action", body))
        .catch(err => { if (err.message !== "login" && kind !== "hold") toast(err.message); });
    }
    function release() {
      if (!held) return;
      held = false; clearInterval(timer); b.classList.remove("hit");
      send("up");
    }
    b.addEventListener("pointerdown", e => {
      e.preventDefault();  // no focus change, no double-tap zoom
      if (held) return;
      held = true;
      try { b.setPointerCapture(e.pointerId); } catch (err) {}
      b.classList.add("hit");
      if (navigator.vibrate) navigator.vibrate(8);
      send("down", {mods: Array.from(mods)});
      mods.clear(); setMods();
      timer = setInterval(() => send("hold"), 400);
    });
    b.addEventListener("pointerup", release);
    b.addEventListener("pointercancel", release);
    b.addEventListener("lostpointercapture", release);
    b.addEventListener("contextmenu", e => e.preventDefault());
  });
  async function sendLine() {
    const input = $("#kbtext"), text = input.value.trim();
    if (!text) { toast("Type a line first"); return; }
    try { await api("/api/action", {action: "text", text: text}); input.value = ""; toast("Sent"); }
    catch (err) { if (err.message !== "login") toast(err.message); }
  }
  $("#kbsend").addEventListener("click", sendLine);
  $("#kbtext").addEventListener("keydown", e => { if (e.key === "Enter") { e.preventDefault(); sendLine(); } });
  window.addEventListener("resize", sizeKb);
  try { if (localStorage.getItem("l2h-kb")) showKb(true); } catch (e) {}
})();
// Full screen: the game screen fills the phone, turned to landscape. In the
// Android app the app does it (window.L2App); in a browser, Chrome does.
function setFull(on) {
  document.body.classList.toggle("full", on);
  $("#fsbtn").textContent = on ? "✕" : "⛶";
  if (window.L2App) { L2App.setFullscreen(on); return; }
  try {
    if (on && !document.fullscreenElement) {
      document.documentElement.requestFullscreen().then(() => screen.orientation?.lock?.("landscape")).catch(() => {});
    } else if (!on && document.fullscreenElement) {
      screen.orientation?.unlock?.(); document.exitFullscreen().catch(() => {});
    }
  } catch (e) {}
}
function exitFullscreen() { if (document.body.classList.contains("full")) { setFull(false); return true; } return false; }
$("#fsbtn").addEventListener("click", e => { e.stopPropagation(); setFull(!document.body.classList.contains("full")); });
document.addEventListener("fullscreenchange", () => { if (!document.fullscreenElement && !window.L2App) {
  document.body.classList.remove("full"); $("#fsbtn").textContent = "⛶"; } });
function stopStream() {
  streamGen++;  // ends the frame-pulling loop
  const img = $("#screen .stream");
  if (img) { if (img._stop) img._stop(); img.onerror = null; if (img.tagName === "IMG") img.src = ""; img.remove(); }
}
async function refresh() {
  clearTimeout(refresh.timer);
  if (!token) { showLogin(); return; }
  try { render(await api("/api/state")); $("#conn").className = "dot on"; }
  catch (e) { $("#conn").className = "dot off"; if (e.message === "login") return; }
  refresh.timer = setTimeout(refresh, 700);
}
document.addEventListener("visibilitychange", () => { if (document.hidden) stopStream(); else refresh(); });
refresh();
</script>
</body></html>
"""


def main():
    if MINIMIZE_CONSOLE:
        minimize_console()
    try:
        sys.stdout = Tee(sys.stdout, LOG_PATH)
        sys.stderr = Tee(sys.stderr, LOG_PATH)
    except OSError as e:
        print(f"Could not open the log file {LOG_PATH}: {e}")
    print(f"--- started (log: {LOG_PATH}) ---")
    if not ensure_license():
        print("LICENSE: no valid license - quitting.")
        return 0
    load_character_names()

    # The local AI model (gemma3, ~8 GB) is NOT loaded at startup any more: AI
    # Hunt loads it when you turn it on and unloads it when you turn it off, so
    # it only costs memory while it's actually in use.

    workers = [
        start_background(clicker_loop, "clicker"),
        start_background(screenshot_loop, "screenshots"),
        start_background(target_memory_loop, "target-memory"),
        start_background(name_memory_loop, "name-memory"),
        start_background(player_watch_loop, "player-watch"),
        start_background(named_radar_loop, "named-radar"),
        start_background(zone_map_loop, "zone-map"),
        start_background(spam_loop, "spam"),
        start_background(mirror_loop, "mirror"),
        start_background(mirror_ress_loop, "mirror-ress"),
        start_background(autowalk_loop, "autowalk"),
        start_background(roam_loop, "auto-roam"),
        start_background(geowalk_loop, "auto-walk"),
        start_background(skill_rotation_loop, "skills"),
        start_background(wtp_loop, "wtp"),
        start_background(autopilot_loop, "autopilot"),
        start_background(retaliate_loop, "retaliate"),
        start_background(ress_loop, "auto-ress"),
        start_background(party_ress_loop, "party-ress"),
        start_background(wa_alert_loop, "wa-alert"),
        start_background(phone_loop, "phone"),
    ]

    def stop_workers():
        for _, stop in workers:
            stop.set()
        ai_stop()  # don't leave the agent playing (or holding keys) with no way to stop it

    try:
        # The overlay runs on the main thread until Quit or Ctrl+C. Other
        # work belongs in another start_background() function. The latest
        # target name is current_target.get() (None if no target).
        Overlay(on_quit=stop_workers).run()
    except KeyboardInterrupt:
        print("\nQuit by Ctrl+C.")
    finally:
        for _, stop in workers:
            stop.set()
        for thread, _ in workers:
            thread.join(timeout=3)
    return 0


if __name__ == "__main__":
    sys.exit(main())
