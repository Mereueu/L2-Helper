"""Walk by the geodata: plan paths round trees, rocks and walls before
reaching them, and follow them.

    py -3.14 l2_geonav.py <character name> [minutes] [goal x,y]     (as administrator)

- Where am I: straight from the game's memory (l2_reader) every step; if that
  reader can't open, /loc typed into the chat every few seconds and read from
  the system-message window ("Current location: x / y / z") as a fallback.
- The path: A* on the geodata (l2_geodata) from here to the goal, keeping
  away from trees and walls, then straightened wherever the way is clear (soft
  curves).
- Driving: keyboard + geodata only - no minimap, no mouse, no vision model.
  W/A/S/D move in 8 directions; we never turn the camera, so the world angle W
  walks (cam0) is learned from our own motion, and we hold the key combo whose
  direction is nearest the heading we want. Keys are posted straight to the
  game's window when it isn't in front, so the walk runs in the background.
- Lost: no /loc we believe for LOC_LOST seconds while walking, or no path to
  any spot from where we think we are - W let go and /loc read afresh (and
  with still no path from there, the walk stops).
- Goal: the given x,y; or exploring - a new reachable point 1500-3000 units
  away, away from where we've been.
- Blocked by something the geodata lacks (/loc unchanged while walking):
  the spot ahead is marked as an obstacle (learned_obstacles.json next
  to the geodata folder, used by every later walk), a step back (S), and a
  new path round it.
- A fight (Auto Hunt has a target): hold still, no /loc; after it, read
  /loc again and plan from there. In L2 Helper this is the AUTO WALK button.
- Safety (in L2 Helper, which reads HP and the attack icon): the character
  dead (HP empty) or a player attacking - the walk stops.
No left clicks. Esc stops it (from the command line). Log and pictures:
Capture\\geonav\\<name>_<time>\\.
"""
import asyncio
import ctypes
import json
import math
import os
import random
import re
import sys
import time

import numpy as np
from PIL import Image, ImageDraw

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import random_clicker as r  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_geodata as G  # noqa: E402
import l2_minimap as M  # noqa: E402
import l2_seeing as S  # noqa: E402
from l2_recorder import find_game  # noqa: E402
from l2_replay import VK  # noqa: E402

VK_ESCAPE, VK_RETURN = 0x1B, 0x0D
LOC_EVERY = 3.0  # seconds between /loc readings while walking
LOC_EVERY_TIGHT = 1.2  # and where walls are near: less than TIGHT_ROOM units of room
TIGHT_ROOM, ROOM_MAX = 160, 400  # world units
Z_JUMP = 300  # world units: a /loc height this far off the last one is taken for misread (3 in a row: believed)
LOOK_AHEAD = 160  # world units: steer at the path point this far ahead
ARRIVED = 150  # world units from the goal: there (closer, the direction to it flips about)
SPOT_NEAR = 250  # world units from a saved spot: near enough, on to the next one
PATH_ARRIVE = 90  # world units: how near a recorded-path breadcrumb counts as reached (tighter than a spot)
PATH_RECORD_GAP = 120  # world units between breadcrumbs while recording a path
PATH_RECORD_TURN = 25  # degrees of heading change that also drops a breadcrumb (so corners stay sharp)
PATH_RECORD_MIN = 32  # world units: the least move a corner breadcrumb needs
PATH_RECORD_DT = 0.15  # seconds between position samples while recording
# Keyboard + geodata steering: W/A/S/D move the character in eight directions
# 45 degrees apart, relative to where the camera faces (measured offsets from
# W: 0, +/-45, +/-90, +/-135, 180; +left, -right). We never turn the camera -
# we learn its world angle (cam0) from our own motion and hold the key combo
# whose direction is nearest the heading we want.
WASD_COMBOS = [(0.0, ("W",)), (45.0, ("W", "A")), (90.0, ("A",)), (135.0, ("S", "A")),
               (180.0, ("S",)), (-135.0, ("S", "D")), (-90.0, ("D",)), (-45.0, ("W", "D"))]
WASD_LEARN_MOVE = 24  # world units moved before the observed heading is trusted to update cam0
CLEAN_MIN = 70  # world units/sec: a move at least this fast counts as clean (unobstructed) for calibrating cam0
# Hunt zone: a fight may drag us out of it a little, but not far. More than
# ZONE_OUT_MARGIN past the zone's edge, the walker turns the game's Auto Hunt
# off (Z), walks back, and once inside the zone turns Auto Hunt on again (Z).
ZONE_OUT_MARGIN = 200  # world units past the radius
AUTO_HUNT_VK = 0x5A  # Z: the game's Auto Hunt on/off
# Spam keeps pressing skills while we walk back, so the target the fight had
# stays selected: Esc it right after Z, and again (at most this often) if a
# target shows up while walking back.
ZONE_ESC_EVERY = 1.0
# Follow mode: the hunt zone's centre tracks another character (read live from
# memory) instead of standing still, so your character hunts wherever they go.
ANCHOR_REFRESH = 0.35  # seconds between reads of the followed character's position
FOLLOW_REPLAN = 150  # world units the followed character moves before we re-plan the path to them
HUNT_DETOUR = 700  # world units: on a path, divert to a wanted monster this near, then resume
HUNT_CHECK = 0.6   # seconds between scans for wanted monsters while walking a path
MAX_HUNT_DZ = 800  # world units: ignore a wanted monster this far above/below us - another floor
# or cliff Auto Hunt can't reach (L2J's autoplay uses the same 800)
ATTACK_RANGE = 100  # world units: this close to a wanted monster, select and attack it
TARGET_TRIES = 3    # presses of the target key to land on a wanted monster (cycling the nearest few)
TARGET_SETTLE = 0.12  # seconds after the target key before memory shows the new selection
ATTACK_EVERY = 1.0  # seconds between attack attempts (don't spam the hotbar key)
REENGAGE_EVERY = 1.5  # seconds between re-pressing attack during a fight (a buff/potion can interrupt it)
ENGAGE_GRACE = 3.0  # seconds after selecting a target before a 0-HP read counts as dead (let HP load / the hit land)
STUCK_SECS = 1.6   # seconds making no headway toward the steering target before we unstick
STUCK_MOVE = 24    # world units of movement that counts as "still going" (resets the stuck timer)
TRAIL_CLEARANCE = 8  # cells (128 units) a generated trail keeps from walls (wider than a plain path)
CLEARANCE = 7  # cells (112 units): keep this far from trees, walls and drops where possible (height jumps count as walls)
SLOPE_FREE = 8  # height change per cell (16 units) that costs nothing extra (~27 degrees)
SLOPE_COST = 6  # extra cost of steeper ground, growing with the square of the slope
LOC_LOST = 9.0  # seconds walking without a /loc we believe: stop and read where we are
# The geodata as a collision sensor: a wall (or learned obstacle) this near
# ahead - keys let go, re-aimed, moving again once clear.
SENSE_STOP = 48  # world units
LOOK_AHEAD = 320  # world units: a wall this far ahead in our path makes us re-plan round it early (before we reach it)
SENSE_SIDE = (20, 14)  # degrees to each side, and world units free there needed (more: gaps' sides stop us)
SENSE_SAME, SENSE_OFF = 40, 3.0  # held up that long twice within this many units: the sensor off this many seconds
SENSE_WAIT = 2.0  # seconds held up by it: our position may be off - read /loc
STEP_OUT = 56  # world units out of a cell open only some ways, before the path (more than SENSE_STOP)
REPLAN_EVERY = 1.5  # seconds at least between new paths for the next point being out of sight
# Blocked by something the geodata doesn't have (/loc unchanged while walking):
BLOCK_AHEAD, BLOCK_RADIUS = 56, 48  # world units: the obstacle marked this far ahead, this big
BACK_OFF = 0.4  # seconds of S after bumping
# Obstacles learned that way, kept for the next walks (next to the geodata folder).
LEARNED_PATH = os.path.join(os.path.dirname(G.GEO_DIR), "learned_obstacles.json")
LEARNED_HEIGHT = 200  # world units: a learned obstacle closes cells only near its height
EXPLORE_RANGE = (1500, 3000)  # world units to the next exploring goal
ROUTE_FROM = 3000  # a goal further than this: plan a route of waypoints first (l2_route)
SEARCH_MARGIN = 120  # cells round start and goal the path search may use
OPEN_NEAR = 6  # cells: a start or goal boxed in by closed cells moves to an open one this near
SKIP_REREAD = 3  # waypoints in a row with no path to them: read /loc afresh
FINE_ROUTE = 12000  # world units: a spot this near is planned to finely (at our height), not by l2_route
FINE_NODES = 1500000  # cells the floor-following search (l2_geodata's Region.path) may look at
STAIR_EVERY = 20  # cells (320 units) along that search's path between waypoints
REGIONS_KEEP = 9  # geodata regions kept loaded (the 9 used last)
PLAN_CELLS_MAX = 1500 * 1500  # cells: a fine path searched over no more (~24000 units square)
LOC_RE = re.compile(r"Current\s*location\s*[:;.]?\s*(-?\d[\d,.]*)\s*/\s*(-?\d[\d,.]*)(?:\s*/\s*(-?\d[\d,.]*))?",
                    re.I)
MAX_SPEED = 300  # world units per second: a /loc further off than this is misread
FIGHT_GRACE = 1.5  # seconds after a fight (target gone) before walking on
REST_MAX = 300  # seconds of sitting at most, then walk on anyway
DEAD_READINGS = 3  # HP read as empty this many times in a row (a second apart): dead
user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def num(text):
    return int(text.replace(",", "").replace(".", ""))


def type_loc(command="/loc"):
    """Type a chat command (/loc, /sit...) into the game in front (Enter, it, Enter)."""
    r.press_key(VK_RETURN)
    time.sleep(0.15)
    r.type_text(command)
    r.press_key(VK_RETURN)


# "15,472 / 142,880 / -2,688" (the height may be missing - wrapped to the next line)
# (the OCR reads a thousands comma as a dot now and then)
COORD_RE = re.compile(r"(-?\d{1,3}(?:[,.]\d{3})+|-?\d{2,6})\s*/\s*(-?\d{1,3}(?:[,.]\d{3})+|-?\d{2,6})"
                      r"\s*/\s*(-?\d{1,3}(?:[,.]\d{3})*|-?\d{1,6})?")
NEAR_RE = re.compile(r"^\s*\(?\s*Near\s+(?:the\s+)?([^)]{2,40})\)?", re.I)
# Longer lines wrap otherwise ("Current Location: 188,426 /", "-78,400 /",
# and the heights in a column of their own: "-7,080 (near the").
_NUM = r"-?\d{1,3}(?:[,.]\d{3})+|-?\d{1,6}"
X_ONLY_RE = re.compile(rf"({_NUM})\s*/\s*$")
Y_NEXT_RE = re.compile(rf"^\s*({_NUM})\s*/\s*({_NUM})?\s*$")
Z_ALONE_RE = re.compile(rf"^\s*({_NUM})\s*\(\s*near\b", re.I)
Z_WRAPPED_RE = re.compile(rf"^\s*({_NUM})\s*(?:\(|$)")  # a wrapped height: the number alone (not "9 days")


def read_loc_line(game, engine):
    """The newest 'Current location: x / y / z (Near ...)' in the system-
    message window: (x, y, z or None, place name or None), or None."""
    coords, name = read_loc_lines(game, engine)
    return (*coords[-1], name) if coords else None


def read_loc_lines(game, engine):
    """All 'Current location' readings shown in the system-message window,
    oldest first: ([(x, y, z or None), ...], newest place name or None)."""
    gx, gy, gw, gh = r.game_client_rect(game)
    boxes = asyncio.run(r.ocr_boxes(engine, *r.capture_region(
        gx, gy + int(gh * 0.12), int(gw * 0.3), int(gh * 0.8), 2)))
    return parse_loc_lines(screen_rows(boxes))


def screen_rows(boxes):
    """The OCR's pieces of text (text, x0, y0, x1, y1) put back together as
    the rows on screen, top to bottom: it may cut one row into columns (the
    numbers of a /loc line apart from its label) and give them in any order."""
    rows = []  # [centre y, height, [(x0, text), ...]]
    for text, x0, y0, x1, y1 in sorted(boxes, key=lambda b: (b[2] + b[4]) / 2):
        cy, h = (y0 + y1) / 2, max(1, y1 - y0)
        if rows and abs(cy - rows[-1][0]) < 0.5 * min(h, rows[-1][1]):
            rows[-1][2].append((x0, text))
        else:
            rows.append([cy, h, [(x0, text)]])
    return [" ".join(t for _, t in sorted(parts)) for _, _, parts in rows]


def parse_loc_lines(lines):
    """read_loc_lines from the OCR's lines of the system-message window."""
    lines = [line.replace(" ,", ",") for line in lines]
    # The OCR may read the window as two columns - all the "Current
    # location:" labels first, then all the number lines - so the number
    # lines ("x / y / z", the height sometimes on the next line) are read on
    # their own; they come top to bottom, the newest last.
    coords, used, heights = [], set(), []
    for i, line in enumerate(lines):
        if i in used:
            continue
        zm = Z_ALONE_RE.match(line)
        if zm:
            try:
                heights.append(num(zm.group(1)))
            except ValueError:
                pass
            continue
        m = COORD_RE.search(line)
        if not m:
            # "...: x /" with "y /" (or "y / z") on the next line
            xm = X_ONLY_RE.search(line)
            ym = Y_NEXT_RE.match(lines[i + 1]) if xm and i + 1 < len(lines) else None
            if ym:
                used.add(i + 1)
                try:
                    z = num(ym.group(2)) if ym.group(2) else None
                    coords.append((num(xm.group(1)), num(ym.group(1)),
                                   z if z is None or abs(z) <= 20000 else None))
                except ValueError:
                    pass
            continue
        try:
            x, y = num(m.group(1)), num(m.group(2))
            z = num(m.group(3)) if m.group(3) else None
        except ValueError:
            continue
        if z is None and i + 1 < len(lines):  # the height wrapped onto the next line
            nz = Z_WRAPPED_RE.match(lines[i + 1])
            if nz and i + 2 < len(lines) and Z_ALONE_RE.match(lines[i + 1]) and Z_ALONE_RE.match(lines[i + 2]):
                nz = None  # not its own: the first of a column of heights (matched up below)
            elif nz and Z_ALONE_RE.match(lines[i + 1]):
                used.add(i + 1)
            if nz:
                try:
                    z = num(nz.group(1))
                except ValueError:
                    z = None
        if z is not None and abs(z) > 20000:
            z = None  # the height was cut off and another number read instead
        coords.append((x, y, z))
    if not coords:
        return [], None
    # Heights read in a column of their own: the newest last, as the readings.
    for k in range(1, min(len(coords), len(heights)) + 1):
        if coords[-k][2] is None:
            coords[-k] = (coords[-k][0], coords[-k][1], heights[-k])
    # The place name: "(Near the Town of Dion)" - often split over lines/columns.
    text = " ".join(lines)
    names = re.findall(r"(?i:near)\s+(?:the\s+)?([A-Z][^()]{1,40}?)\)", text)
    name = names[-1].split(":")[-1].strip() if names else None  # not "Current location: ..."
    return coords, name or None


def read_location_now(game, engine=None, typing_lock=None):
    """Bring the game to the front, type /loc and read it: (x, y, z, place
    name) or None. For saving a spot."""
    engine = engine or r.create_ocr_engine()
    r.switch_to_game(game)
    end = time.monotonic() + 3.0  # the click on the overlay may hold the front a moment
    while user32.GetForegroundWindow() != game:
        if time.monotonic() > end:
            return None
        time.sleep(0.1)
    time.sleep(0.3)
    before, _ = read_loc_lines(game, engine)  # what's shown already (old lines)
    if typing_lock is not None and not typing_lock.acquire(timeout=5):
        return None
    try:
        type_loc()
    finally:
        if typing_lock is not None:
            typing_lock.release()
    # Only a new line counts: wait until the readings shown have changed
    # (a line added, or the window scrolled on by one).
    end = time.monotonic() + 2.5
    while time.monotonic() < end:
        time.sleep(0.4)
        after, name = read_loc_lines(game, engine)
        if after and after != before:
            return (*after[-1], name)
    return None


class GeoMap:
    """The regions the character walks in, loaded as needed, with a walkable
    grid (cell open all round at about our height) and distance to obstacles."""

    def __init__(self):
        self.regions = {}
        # Cells (world x // 16, y // 16, height) closed by obstacles we bumped
        # into that the geodata lacks - kept in LEARNED_PATH for the next walks.
        self.learned = {}
        try:
            with open(LEARNED_PATH, encoding="utf-8") as f:
                self.learned = {(int(x), int(y)): int(z) for x, y, z in json.load(f)}
        except (OSError, ValueError, TypeError):
            pass

    def block(self, x, y, z, radius=BLOCK_RADIUS):
        """Close the cells round world (x, y) at height z and keep them."""
        cx, cy, n = int(x // G.CELL), int(y // G.CELL), int(math.ceil(radius / G.CELL))
        for dx in range(-n, n + 1):
            for dy in range(-n, n + 1):
                if math.hypot(dx, dy) * G.CELL <= radius:
                    self.learned[(cx + dx, cy + dy)] = int(z)
        try:
            temp = LEARNED_PATH + ".tmp"
            with open(temp, "w", encoding="utf-8") as f:
                json.dump([[x, y, z] for (x, y), z in self.learned.items()], f)
            os.replace(temp, LEARNED_PATH)
        except OSError:
            pass

    def region(self, x, y):
        return self._region(G.region_of(x, y))

    def _region(self, key):
        """Region key, loaded if need be; only the REGIONS_KEEP used last are
        kept (a long patrol crosses many - each takes tens of MB)."""
        reg = self.regions.pop(key, None) or G.Region(*key)
        self.regions[key] = reg  # (now the newest)
        while len(self.regions) > REGIONS_KEEP:
            del self.regions[next(iter(self.regions))]
        return reg

    def room(self, at, z, reach=ROOM_MAX):
        """World units from world point at (height z) to the nearest cell
        that isn't open all round (a wall, a drop, a learned obstacle) - up to reach."""
        c, n = (int(at[0] // G.CELL), int(at[1] // G.CELL)), int(reach // G.CELL)
        nswe, _ = self.window(c[0] - n, c[1] - n, c[0] + n + 1, c[1] + n + 1, z)
        if nswe is None:
            return 0.0
        closed = np.argwhere(nswe != 15)
        if not len(closed):
            return float(reach)
        return min(float(reach), float(np.hypot(*(closed - n).T).min()) * G.CELL)

    def plan(self, start, goal, z, clearance=None):
        """A* on cells (8 directions) between start and goal (world x, y),
        avoiding cells near obstacles. `clearance`: cells to keep from walls
        (default CLEARANCE). Returns world points or None."""
        clr = CLEARANCE if clearance is None else clearance
        import cv2
        # World cells (world // 16) - the search area may span region borders.
        s = (int(start[0] // G.CELL), int(start[1] // G.CELL))
        g = (int(goal[0] // G.CELL), int(goal[1] // G.CELL))
        x0, y0 = min(s[0], g[0]) - SEARCH_MARGIN, min(s[1], g[1]) - SEARCH_MARGIN
        x1, y1 = max(s[0], g[0]) + SEARCH_MARGIN, max(s[1], g[1]) + SEARCH_MARGIN
        if (x1 - x0) * (y1 - y0) > PLAN_CELLS_MAX:
            return None  # too far for this (that's l2_route's job)
        nswe, zz = self.window(x0, y0, x1, y1, z)
        if nswe is None:
            return None
        free = (nswe == 15)
        # steep steps count as blocked too
        free[1:, :] &= np.abs(zz[1:, :] - zz[:-1, :]) <= G.MAX_STEP
        free[:-1, :] &= np.abs(zz[1:, :] - zz[:-1, :]) <= G.MAX_STEP
        free[:, 1:] &= np.abs(zz[:, 1:] - zz[:, :-1]) <= G.MAX_STEP
        free[:, :-1] &= np.abs(zz[:, 1:] - zz[:, :-1]) <= G.MAX_STEP
        dist = cv2.distanceTransform(free.astype(np.uint8), cv2.DIST_L2, 3)
        penalty = np.where(dist < clr, (clr - dist) * 3.0, 0.0)
        # Slopes: gentle ones are free, steeper ones cost more and more - so
        # the path goes round a hill rather than up and over it.
        slope = np.zeros(zz.shape, np.float32)
        dzx = np.abs(np.diff(zz, axis=0)).astype(np.float32)
        dzy = np.abs(np.diff(zz, axis=1)).astype(np.float32)
        slope[1:, :] = np.maximum(slope[1:, :], dzx)
        slope[:-1, :] = np.maximum(slope[:-1, :], dzx)
        slope[:, 1:] = np.maximum(slope[:, 1:], dzy)
        slope[:, :-1] = np.maximum(slope[:, :-1], dzy)
        penalty = penalty + SLOPE_COST * np.clip((slope - SLOPE_FREE) / G.CELL, 0, None) ** 2
        ls, lg = (s[0] - x0, s[1] - y0), (g[0] - x0, g[1] - y0)
        if not (0 <= lg[0] < free.shape[0] and 0 <= lg[1] < free.shape[1]):
            return None
        # Standing (or a spot saved) right against a wall or statue: the cells
        # there are often closed on one side, which counts as closed - start
        # (end) at the nearest open cell instead, the bit to it walked straight.
        ls, lg = self._open_pair(free, ls, lg)
        if ls is None:
            return None
        free[ls] = True
        import heapq
        moves = [(1, 0, 1.0), (-1, 0, 1.0), (0, 1, 1.0), (0, -1, 1.0),
                 (1, 1, 1.414), (1, -1, 1.414), (-1, 1, 1.414), (-1, -1, 1.414)]
        best = {ls: 0.0}
        came = {}
        heap = [(0.0, 0.0, ls)]
        while heap:
            _, cost, c = heapq.heappop(heap)
            if c == lg:
                break
            if cost > best.get(c, 1e18):
                continue
            for dx, dy, step in moves:
                nx, ny = c[0] + dx, c[1] + dy
                if not (0 <= nx < free.shape[0] and 0 <= ny < free.shape[1]) or not free[nx, ny]:
                    continue
                if dx and dy and not (free[c[0] + dx, c[1]] and free[c[0], c[1] + dy]):
                    continue  # no cutting corners
                nc = cost + step + penalty[nx, ny]
                if nc < best.get((nx, ny), 1e18):
                    best[(nx, ny)] = nc
                    came[(nx, ny)] = c
                    heapq.heappush(heap, (nc + math.hypot(nx - lg[0], ny - lg[1]), nc, (nx, ny)))
        if lg not in came and lg != ls:
            return None
        cells, c = [lg], lg
        while c != ls:
            c = came[c]
            cells.append(c)
        cells.reverse()
        # Straighten: skip ahead to the furthest cell in a clear straight line.
        keep, i = [cells[0]], 0
        while i < len(cells) - 1:
            j = len(cells) - 1
            while j > i + 1 and not self._clear(free, dist, cells[i], cells[j], clr):
                j -= 1
            keep.append(cells[j])
            i = j
        return [((cx + x0) * G.CELL + G.CELL // 2, (cy + y0) * G.CELL + G.CELL // 2) for cx, cy in keep]

    def window(self, x0, y0, x1, y1, z):
        """(nswe, height) of world cells [x0, x1) x [y0, y1), at the layer
        nearest height z, stitched from the regions they lie in. Cells with no
        geodata are closed. None if no region there has geodata."""
        nswe = np.zeros((x1 - x0, y1 - y0), np.uint8)
        zz = np.full((x1 - x0, y1 - y0), -32768, np.int32)
        found = False
        n = G.REGION_CELLS
        for rx in range(x0 // n + G.TILE_X_OFFSET, (x1 - 1) // n + G.TILE_X_OFFSET + 1):
            for ry in range(y0 // n + G.TILE_Y_OFFSET, (y1 - 1) // n + G.TILE_Y_OFFSET + 1):
                key = (rx, ry)
                if key not in self.regions and not os.path.exists(os.path.join(G.GEO_DIR, f"{rx}_{ry}.l2j")):
                    continue
                reg = self._region(key)
                gx0, gy0 = (rx - G.TILE_X_OFFSET) * n, (ry - G.TILE_Y_OFFSET) * n  # region's first cell
                ax0, ay0 = max(x0, gx0), max(y0, gy0)
                ax1, ay1 = min(x1, gx0 + n), min(y1, gy0 + n)
                if ax0 >= ax1 or ay0 >= ay1:
                    continue
                found = True
                nswe[ax0 - x0:ax1 - x0, ay0 - y0:ay1 - y0] = reg.nswe[ax0 - gx0:ax1 - gx0, ay0 - gy0:ay1 - gy0]
                zz[ax0 - x0:ax1 - x0, ay0 - y0:ay1 - y0] = reg.z[ax0 - gx0:ax1 - gx0, ay0 - gy0:ay1 - gy0]
                # The layer at our height, where there are several: the
                # window's cells looked up, or the region's multilayer cells
                # gone through - whichever are fewer.
                if (ax1 - ax0) * (ay1 - ay0) < len(reg.layers):
                    cells = ((c, reg.layers.get(c)) for c in
                             ((wx - gx0, wy - gy0) for wx in range(ax0, ax1) for wy in range(ay0, ay1)))
                else:
                    cells = reg.layers.items()
                for (cx, cy), layers in cells:
                    wx, wy = cx + gx0, cy + gy0
                    if layers and ax0 <= wx < ax1 and ay0 <= wy < ay1:
                        h, v = min(layers, key=lambda l: abs(l[0] - z))
                        zz[wx - x0, wy - y0], nswe[wx - x0, wy - y0] = h, v
        for (wx, wy), bz in self.learned.items():  # obstacles we bumped into
            if x0 <= wx < x1 and y0 <= wy < y1 and abs(int(zz[wx - x0, wy - y0]) - bz) < LEARNED_HEIGHT:
                nswe[wx - x0, wy - y0] = 0
        return (nswe, zz) if found else (None, None)

    @staticmethod
    def _open_near(free, c, reach=OPEN_NEAR):
        """[(distance, cell)]: c if it is open, else the open cells within
        reach cells. (Not c with only an open cell beside it: that one may be
        past a corner, which the path never cuts.)"""
        x, y = c
        if free[x, y]:
            return [(0.0, c)]
        return [(math.hypot(dx, dy), (x + dx, y + dy)) for dx in range(-reach, reach + 1)
                for dy in range(-reach, reach + 1)
                if 0 <= x + dx < free.shape[0] and 0 <= y + dy < free.shape[1] and free[x + dx, y + dy]]

    @classmethod
    def _open_pair(cls, free, s, g):
        """Open cells to start and end at for start s and goal g (they
        themselves if open; else the nearest open ones) - joined to each
        other: the nearest open cell to a start on a wall's line can be on
        the wall's wrong side. (None, None) if there are none."""
        import cv2
        near_s, near_g = cls._open_near(free, s), cls._open_near(free, g)
        if not near_s or not near_g:
            return None, None
        _, lab = cv2.connectedComponents(free.astype(np.uint8), connectivity=4)  # 4: no corners cut
        best_g = {}
        for d, c in near_g:
            if d < best_g.get(lab[c], (1e9,))[0]:
                best_g[lab[c]] = (d, c)
        pairs = [(d + best_g[lab[c]][0], c, best_g[lab[c]][1]) for d, c in near_s if lab[c] in best_g]
        if not pairs:
            return None, None
        _, a, b = min(pairs)
        return a, b

    @staticmethod
    def _clear(free, dist, a, b, clearance=CLEARANCE):
        n = int(max(abs(b[0] - a[0]), abs(b[1] - a[1]))) + 1
        for t in np.linspace(0, 1, n):
            x, y = int(round(a[0] + (b[0] - a[0]) * t)), int(round(a[1] + (b[1] - a[1]) * t))
            if not free[x, y] or (dist[x, y] < clearance and t not in (0, 1)):
                return False
        return True

    def random_goal(self, here, z, visited):
        """A walkable point 1500-3000 units away, not near where we've been."""
        reg = self.region(*here)
        for _ in range(200):
            a = random.uniform(0, 2 * math.pi)
            d = random.uniform(*EXPLORE_RANGE)
            x, y = here[0] + math.cos(a) * d, here[1] + math.sin(a) * d
            if G.region_of(x, y) != G.region_of(*here):
                continue
            cx, cy = reg.cell_of(x, y)
            if not (5 <= cx < G.REGION_CELLS - 5 and 5 <= cy < G.REGION_CELLS - 5):
                continue  # (the cells round it would run off the region)
            h, n = reg.layer_at(cx, cy, z)
            if n != 15 or abs(h - z) > 600:
                continue
            if (reg.nswe[cx - 5:cx + 6, cy - 5:cy + 6] != 15).any():
                continue  # not right next to a tree or wall
            if abs(int(reg.z[cx - 5:cx + 6, cy - 5:cy + 6].max()) - int(reg.z[cx - 5:cx + 6, cy - 5:cy + 6].min())) > 120:
                continue  # not on a steep slope
            if any(math.hypot(x - vx, y - vy) < 800 for vx, vy in visited):
                continue
            return x, y
        return None

    def zone_goal(self, center, radius, here, z, visited):
        """A walkable point inside the circle (center, radius) to roam to -
        uniformly within the disk, so the character wanders the zone but never
        crosses the edge. Spread from the last few spots it went to; the circle
        is convex, so walking to an inside point from inside never leaves it
        (and from outside, after a fight dragged us out, heads back in).
        Falls back to the centre when nothing walkable is found."""
        reg = self.region(*center)
        for _ in range(300):
            a = random.uniform(0, 2 * math.pi)
            d = radius * math.sqrt(random.uniform(0, 1))  # uniform over the disk
            x, y = center[0] + math.cos(a) * d, center[1] + math.sin(a) * d
            if G.region_of(x, y) != G.region_of(*center):
                continue
            cx, cy = reg.cell_of(x, y)
            if not (5 <= cx < G.REGION_CELLS - 5 and 5 <= cy < G.REGION_CELLS - 5):
                continue
            h, n = reg.layer_at(cx, cy, z)
            if n != 15 or abs(h - z) > 600:
                continue
            if (reg.nswe[cx - 5:cx + 6, cy - 5:cy + 6] != 15).any():
                continue  # not right next to a tree or wall
            if math.dist((x, y), here) < min(250.0, radius * 0.4):
                continue  # actually move somewhere
            if any(math.hypot(x - vx, y - vy) < 300 for vx, vy in visited[-8:]):
                continue
            return x, y
        return tuple(center[:2])  # nothing found: head to the middle


ROUTES_PATH = os.path.join(os.path.dirname(G.GEO_DIR), "learned_routes.json")
ROUTE_NEAR = 1500  # world units: a route planned from this near (to the same spot) is used again


def _route_key(start, dest):
    """Routes are kept by where they start (rounded to ROUTE_NEAR) and the exact spot."""
    return f"{round(start[0] / ROUTE_NEAR)},{round(start[1] / ROUTE_NEAR)}>{dest[0]:.0f},{dest[1]:.0f}"


def _load_routes():
    try:
        with open(ROUTES_PATH, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def _save_routes(routes):
    try:
        temp = ROUTES_PATH + ".tmp"
        with open(temp, "w", encoding="utf-8") as f:
            json.dump(routes, f)
        os.replace(temp, ROUTES_PATH)
    except OSError:
        pass


# -- recorded paths: a dense, ordered trail of (x, y, z) breadcrumbs the player
# walked, saved by name and replayed by the walker (GeoWalker(path=...)).
PATHS_DIR = os.path.join(os.path.dirname(G.GEO_DIR), "walk_paths")


def _path_file(name):
    safe = re.sub(r"[^\w .-]", "_", str(name)).strip() or "path"
    return os.path.join(PATHS_DIR, safe + ".json")


def list_paths():
    """Names of the saved recorded paths, newest first."""
    try:
        files = [f for f in os.listdir(PATHS_DIR) if f.endswith(".json")]
    except OSError:
        return []
    files.sort(key=lambda f: os.path.getmtime(os.path.join(PATHS_DIR, f)), reverse=True)
    names = []
    for f in files:
        try:
            with open(os.path.join(PATHS_DIR, f), encoding="utf-8") as fh:
                names.append(json.load(fh).get("name") or os.path.splitext(f)[0])
        except (OSError, ValueError, AttributeError):
            names.append(os.path.splitext(f)[0])
    return names


def load_path(name):
    """A saved path's (x, y, z) breadcrumbs, or None."""
    try:
        with open(_path_file(name), encoding="utf-8") as f:
            pts = json.load(f).get("points")
        return [tuple(p) for p in pts] if pts else None
    except (OSError, ValueError, TypeError, AttributeError):
        return None


def save_path(name, points):
    """Save a recorded path's breadcrumbs under name; returns the file path."""
    os.makedirs(PATHS_DIR, exist_ok=True)
    data = {"name": name, "recorded": time.strftime("%Y-%m-%d %H:%M:%S"),
            "points": [[round(p[0]), round(p[1]), round(p[2])] for p in points]}
    target = _path_file(name)
    tmp = target + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f)
    os.replace(tmp, target)
    return target


def delete_path(name):
    try:
        os.remove(_path_file(name))
        return True
    except OSError:
        return False


def record_path(game, stop, note=print, reader=None, esc_stops=False):
    """Sample the character's position (straight from memory) while you walk,
    dropping a breadcrumb every PATH_RECORD_GAP units, and at corners. Presses
    no keys - you drive. Ends when `stop` is set (or Esc, if esc_stops).
    Returns the trail as a list of [x, y, z]."""
    own = reader is None
    if reader is None:
        try:
            import l2_reader
            reader = l2_reader.Reader(r._window_pid(game))
            reader.open()
            reader.setup()
        except Exception as e:
            note(f"can't record - the memory position reader is off: {e}")
            return []
    note(f"recording a path: walk it (a breadcrumb every {PATH_RECORD_GAP:.0f} units). Stop to finish.")
    pts, last, last_head = [], None, None
    try:
        while not stop.is_set():
            if esc_stops and user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
                break
            try:
                loc = reader.location()
            except Exception as e:
                note(f"memory read failed while recording ({e}) - stopping")
                break
            if loc is not None:
                x, y, zz = loc
                if last is None:
                    pts.append((x, y, zz))
                    last = (x, y)
                else:
                    d = math.hypot(x - last[0], y - last[1])
                    head = math.degrees(math.atan2(-(y - last[1]), x - last[0])) if d > 1 else last_head
                    turned = (last_head is not None and head is not None
                              and abs(M.angle_diff(head, last_head)) >= PATH_RECORD_TURN)
                    if d >= PATH_RECORD_GAP or (turned and d >= PATH_RECORD_MIN):
                        pts.append((x, y, zz))
                        last, last_head = (x, y), head
                        if len(pts) % 10 == 0:
                            note(f"{len(pts)} breadcrumbs")
            time.sleep(PATH_RECORD_DT)
    finally:
        if own:
            reader.close()
    note(f"recorded {len(pts)} breadcrumbs")
    return [list(p) for p in pts]


def _densify(geo, start, points, z0, gap):
    """Resample the polyline (start -> points) by arc length into breadcrumbs
    about `gap` units apart, FOLLOWING the polyline's shape (so it tracks the
    route round walls, not a straight line between far-apart route points), each
    with the geodata floor height there."""
    poly = [(float(start[0]), float(start[1]))] + [(float(p[0]), float(p[1])) for p in points]
    out, z, carry = [], z0, 0.0
    for a, b in zip(poly, poly[1:]):
        d = math.dist(a, b)
        if d < 1e-6:
            continue
        ux, uy = (b[0] - a[0]) / d, (b[1] - a[1]) / d
        s = gap - carry
        while s <= d:
            x, y = a[0] + ux * s, a[1] + uy * s
            try:
                reg = geo.region(x, y)
                z, _ = reg.layer_at(*reg.cell_of(x, y), z)
            except Exception:
                pass
            out.append((x, y, z))
            s += gap
        carry = d - (s - gap)
    return out


def _refine_leg(geo, a, b, z, clearance):
    """A fine, clearance-checked point list from a to b. Short legs go straight
    to the geodata A*; long ones (too big for that) get a coarse l2_route first,
    then each ~8000-unit chunk of it is re-planned with the fine A* - so the
    whole leg follows walkable ground and never cuts across a wall."""
    leg = geo.plan(a, b, z, clearance=clearance)
    if leg:
        return leg
    try:
        import l2_route
        pts = l2_route.route(a, b, progress=None)
    except Exception:
        pts = None
    if not pts:
        return None
    coarse = [tuple(a[:2])] + [tuple(p[:2]) for p in pts] + [tuple(b[:2])]
    subs, acc = [coarse[0]], 0.0
    for i in range(1, len(coarse)):
        acc += math.dist(coarse[i - 1], coarse[i])
        if acc >= 8000 or i == len(coarse) - 1:
            subs.append(coarse[i])
            acc = 0.0
    leg, cur = [], subs[0]
    for sg in subs[1:]:
        sub = geo.plan(cur, sg, z, clearance=clearance)
        leg += sub if sub else [sg]  # a chunk the fine A* can't do: straight (rare)
        cur = sg
    return leg or None


def trail_between(spots, note=print, gap=PATH_RECORD_GAP):
    """A dense breadcrumb trail over the geodata (C:\\Claude\\geodata) through
    the given spots in order - each leg is A*-planned (backtracking from goal
    to start) and, if too far for that, routed with l2_route, then filled in to
    walkable breadcrumbs. Returns [[x, y, z], ...] or None if any leg has no
    path. The result saves/walks exactly like a recorded path."""
    spots = [s for s in spots if s]
    if len(spots) < 2:
        return None
    geo = GeoMap()
    z0 = spots[0][2] if len(spots[0]) > 2 and spots[0][2] is not None else 0
    trail = [(float(spots[0][0]), float(spots[0][1]), float(z0))]
    for a, b in zip(spots, spots[1:]):
        z = a[2] if len(a) > 2 and a[2] is not None else z0
        leg = _refine_leg(geo, (a[0], a[1]), (b[0], b[1]), z, TRAIL_CLEARANCE)
        if not leg:
            note(f"no geodata path from {a[0]:.0f},{a[1]:.0f} to {b[0]:.0f},{b[1]:.0f}")
            return None
        if math.dist(leg[-1], (b[0], b[1])) > 1:
            leg = list(leg) + [(b[0], b[1])]
        trail += _densify(geo, trail[-1][:2], leg, z, gap)
        if len(b) > 2 and b[2] is not None:
            z0 = b[2]
    note(f"trail: {len(trail)} breadcrumbs through {len(spots)} spots")
    return [[round(p[0]), round(p[1]), round(p[2])] for p in trail]


class GeoWalker:
    """Walks one character by the geodata until told to stop.

    game: its window. stop: a threading.Event that ends the walk. busy(): True
    while it must not walk or type (a fight - Auto Hunt has a target - or the
    helper typing something); after that it reads /loc and plans again.
    esc_stops: Esc ends it (the command line); in the helper the button does.
    note(text): where to log. folder: where path pictures go (or None).
    vitals(): the newest {"hp": 0..1 or None, "attacked": bool, "t": when read}
    or None - read in the background (the helper): a player attacking or the
    character dead ends the walk; low HP makes it sit until HP is back up.
    """

    def __init__(self, game, stop, busy=lambda: False, esc_stops=False, note=print,
                 folder=None, goal=None, typing_lock=None, stops=None, loop=False, path=None,
                 wasd=False, fight_pause=False, fighting=None, zone_center=None, zone_radius=None,
                 wanted_types=None, vitals=lambda: None, show_tip=lambda xy: None, dot=None,
                 record=False, see=False, target_key=None, attack_key=None, attack_range=None,
                 anchor_cid=None, center_source=None):
        self.game, self.stop, self.busy = game, stop, busy
        self.record = False  # recording only ever fed the (now removed) vision model
        self.rec = None
        self.see = False  # vision model removed - the geodata is the steering authority
        self.vitals = vitals
        self.hp = None  # the newest HP share read
        self._vitals_t = None  # when the vitals we've seen were read
        self._empty = 0  # HP read as empty this many times in a row
        self.esc_stops, self.note, self.folder = esc_stops, note, folder
        # Where to go: one goal, or saved spots walked in turn (loop: round
        # and round). None of them: explore.
        self.stops = [tuple(s[:2]) for s in (stops or ([goal] if goal else []))]
        # Their heights, when saved with them: of floors stacked there, the one meant.
        self.stop_z = {tuple(s[:2]): s[2] for s in (stops or []) if len(s) > 2 and s[2] is not None}
        self.loop = loop
        # A recorded path to walk: a dense, ordered trail of (x, y, z)
        # breadcrumbs (l2_geonav.load_path). We follow it straight, breadcrumb
        # to breadcrumb - no geodata planning (the trail is already walkable),
        # a tighter arrival radius, and, looping an open trail, we ping-pong
        # along it (there and back) so we never hop across to the start.
        self.path_mode = bool(path)
        self.arrive_near = PATH_ARRIVE if self.path_mode else SPOT_NEAR
        if self.path_mode:
            pts = [tuple(float(c) for c in p[:3]) for p in path]
            if loop and len(pts) > 2 and math.dist(pts[0][:2], pts[-1][:2]) > 2 * SPOT_NEAR:
                pts = pts + pts[-2:0:-1]  # open trail: there and back
            self.stops = [(p[0], p[1]) for p in pts]
            self.stop_z = {(p[0], p[1]): p[2] for p in pts}
        # Steering is keyboard + geodata only - no minimap, no mouse turns, no
        # vision model. cam0 is the world angle W walks (the camera's facing),
        # learned from our own motion; we turn with the arrow keys.
        self.wasd = True
        self.cam0 = None          # the world angle W walks (map deg), calibrated from clean memory moves
        self._wasd_keys = set()   # movement keys held right now
        self._wasd_off = 0.0      # the held combo's offset from cam0 (degrees)
        self._wasd_t0 = None      # when the current combo's measured stretch began
        self._top_speed = 0.0     # fastest move seen (to tell a clean move from a blocked/sliding one)
        self._calib_i = 0         # which combo we're trying while calibrating cam0
        self._calib_t = 0.0       # when we last switched calibration combo
        self._wasd_pos0 = None    # where the current combo started (to measure its real heading)
        self._blend_acc = 0.0     # duty-cycle accumulator for blending two combos (in-between bearings)
        # Pause while a monster is being fought (Auto Hunt has a target), then
        # carry on along the path. fighting(): a fallback "in a fight" check
        # (e.g. the OCR'd target name) for when the memory reader isn't up.
        self.fight_pause = fight_pause
        self.fighting = fighting
        # Hunt zone: roam only inside this circle (centre captured at the start
        # if not given). Random walkable goals within the radius keep it there.
        self.zone_mode = zone_radius is not None
        self.zone_center = tuple(zone_center[:2]) if zone_center else None
        self.zone_radius = zone_radius
        # AI Hunt: an external brain (gemma3) re-points the zone centre each tick -
        # a chosen saved spot, or where the character stands. All the zone
        # machinery (travel to the centre over the geodata, roam, Auto Hunt) is
        # reused; center_source() returns (x, y) or None (keep the current centre).
        self._center_source = center_source
        if center_source is not None and zone_radius is not None:
            self.zone_mode = True
        # Follow mode: the zone's centre tracks another character (anchor_cid),
        # read live from memory, so the whole hunt moves with them. All the zone
        # machinery below (return-to-zone, wanted monsters, roam) is reused.
        self.anchor_cid = (anchor_cid & 0xFFFFFFFF) if anchor_cid else None
        self.anchor_mode = self.anchor_cid is not None
        if self.anchor_mode:
            self.zone_mode = True
        self._anchor_t = 0.0        # when the anchor's position was last read
        self._anchor_seen = False   # have we ever located the anchor
        self._anchor_lost = False   # currently can't find the anchor in range
        self._follow_at = None      # the anchor position the current follow path was planned to
        self.returning = False      # out of the zone: walking back, fights ignored
        self._hunt_off = False      # we turned Auto Hunt off (Z) to walk back; turn it on again
        self._return_esc_t = 0.0    # when we last pressed Esc while walking back
        # Monster type ids to go for (empty = roam to any). A shared set, so the
        # helper's "Add target" updates it live.
        self.wanted_types = wanted_types if wanted_types is not None else set()
        self._diverting = False     # on a path, currently heading to a wanted monster
        self._divert_goal = None    # that monster's position
        self._wanted_t = 0.0        # when we last scanned for wanted monsters
        # Attack a wanted monster once we're right next to it: target_key selects
        # the nearest (an action-bar slot you configure), attack_key swings. We
        # confirm from memory the selection is a wanted type before attacking.
        self.target_key = target_key   # virtual-key code, or None (don't select)
        self.attack_key = attack_key   # virtual-key code, or None (don't attack)
        self.attack_range = ATTACK_RANGE if attack_range is None else float(attack_range)
        self._attack_t = 0.0        # when we last pressed the attack key
        self._reengage_t = 0.0      # when we last re-pressed attack during a fight
        self._engaged_addr = None   # the target we're fighting (its object address)
        self._engaged_t = 0.0       # when we first selected that target (grace before Esc)
        self._geo_region = None     # region the geodata-present check was last run for
        self._geo_here = False      # is there geodata for where we are (the wall sensor needs it)
        self._stuck_pos = None      # where we last made real headway (to notice being pinned)
        self._stuck_t = 0.0         # when that was
        self._stuck_tries = 0       # unstick attempts in a row (each backs off a little further)
        self._stuck_best = 0.0      # closest we've come to the steering target since the anchor
        self._stuck_target = None   # that target - the timer resets when it changes (a waypoint advanced)
        self._was_free = False      # could we move last tick (so a fight ending doesn't look like a stall)
        self.typing_lock = typing_lock
        self.held = set()
        self.camera = None  # map degrees we're moving (cam0 + the held combo's offset); None until calibrated
        self.geo = GeoMap()
        self.routes = _load_routes()  # long routes planned before (learned_routes.json)
        self.w_down = None  # when W was pressed (None: not held)
        self.engine = None
        self.reader = None  # l2_reader.Reader: position straight from memory (None: use /loc)
        self.reached = self.stuck = 0

    # -- input
    def _fg(self):
        """Is the game the window in front? (SendInput reaches it directly;
        otherwise we post the keys to its window so it works in the background.)"""
        return user32.GetForegroundWindow() == self.game

    def key(self, k, down):
        vk = VK[k]
        if self._fg():
            r.send_inputs([r.key_event(vk, up=not down)])
        else:
            r.post_key(self.game, vk, up=not down)  # held key posted to the background game
        if k == "W" and down != (k in self.held):
            self.w_down = time.monotonic() if down else None
        (self.held.add if down else self.held.discard)(k)

    def _resend_held(self):
        """Background only: re-post the held movement keys each tick (as an
        autorepeat), so a long W / strafe hold keeps registering in a game we
        never had keyboard focus on. A no-op while the game is in front."""
        if not self.held or self._fg():
            return
        for k in self.held:
            r.post_key(self.game, VK[k], up=False, repeat=True)

    def release_all(self):
        for k in list(self.held):
            self.key(k, False)

    def _can_move(self):
        """Free to drive the character (keys are posted when the game isn't in
        front): nothing else using the helper, and no fight we pause for. Unlike
        can_act() it does NOT need the game in front - that's only for typing."""
        return not self.busy() and not self._in_fight()

    def check(self):
        if self.stop.is_set():
            raise Stop("turned off")
        if self.esc_stops and user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
            raise Stop("you pressed Esc")
        v = self.vitals()
        if not v or v["t"] == self._vitals_t:
            return
        self._vitals_t = v["t"]
        if v["attacked"]:
            raise Stop("a player is attacking (the attack icon) - Retaliate fights back if it's on")
        self.hp = v["hp"]
        self._empty = self._empty + 1 if self.hp is not None and self.hp <= 0.01 else 0
        if self._empty >= DEAD_READINGS:
            raise Stop("the character died (HP empty)")

    def _in_fight(self):
        """A monster is being fought right now (Auto Hunt has a target): from
        the memory reader when it's up, else the fallback check. Off unless
        fight_pause is set."""
        if not self.fight_pause or self.returning:  # heading back into the zone: no fight holds us
            return False
        if self.reader is not None and getattr(self.reader, "target_off", None) is not None:
            try:
                return self.reader.has_target()
            except Exception:
                return False
        return bool(self.fighting()) if self.fighting else False

    def can_act(self):
        """The game in front and nothing else going on (no fight, no typing)."""
        return user32.GetForegroundWindow() == self.game and not self.busy() and not self._in_fight()

    def _press_vk(self, vk):
        """Tap a virtual-key once (down then up) - posted to the game's window
        when it isn't in front, so Z / Esc / target / attack work backgrounded."""
        if self._fg():
            r.send_inputs([r.key_event(vk)])
            time.sleep(0.03)
            r.send_inputs([r.key_event(vk, up=True)])
        else:
            r.post_keys([(self.game, vk)])

    def _engage_wanted(self, pos):
        """Right next to a wanted monster: select it with the configured target
        key, confirm from memory the selection really is a wanted type, then
        press the attack key. Read-only memory, so we can't set the target - we
        press the game's own keys and verify. Fight-pause then waits out the
        kill and the walk carries on."""
        if not (self.attack_key and self.wanted_types and self.reader is not None):
            return
        if not self._can_move():        # busy or in a fight we pause for
            return
        now = time.monotonic()
        if now - self._attack_t < ATTACK_EVERY:  # don't scan or swing more than once a second
            return
        self._attack_t = now
        try:
            near = self.reader.nearby(origin=tuple(pos[:2]), radius=self.attack_range,
                                      types=self.wanted_types)
        except Exception:
            near = []
        if not near:
            return
        # Already locked onto a wanted monster: just keep swinging.
        try:
            if self.reader.has_target() and self.reader.target_type() in self.wanted_types:
                self._press_vk(self.attack_key)
                return
        except Exception:
            pass
        # Select the nearest and check it's wanted; cycle the nearest few if not.
        for _ in range(TARGET_TRIES):
            if self.target_key:
                self._press_vk(self.target_key)
                time.sleep(TARGET_SETTLE)
            try:
                if self.reader.has_target() and self.reader.target_type() in self.wanted_types:
                    self._press_vk(self.attack_key)
                    self.note(f"attacking a wanted monster (type {self.reader.target_type()})")
                    return
            except Exception:
                break
            if not self.target_key:     # no select key: nothing to cycle
                break

    def _tend_fight(self):
        """While we're paused fighting one of our own wanted monsters: keep the
        attack going (an auto-buff or potion can interrupt it) and, when the
        target dies (HP 0 in memory), press Esc so we don't sit on the corpse
        until it despawns. Only touches targets we engaged - a type we want."""
        if not (self.fight_pause and self.attack_key and self.wanted_types
                and self.reader is not None):
            return
        if user32.GetForegroundWindow() != self.game or self.busy():
            return
        try:
            addr = self.reader.target()
            if not addr:
                self._engaged_addr = None
                return
            dead = self.reader.target_dead()   # True / False / None (can't tell)
            ttype = self.reader.target_type()  # may be cleared (0) on a corpse
        except Exception:
            return
        now = time.monotonic()
        if addr != self._engaged_addr:      # a newly selected target: start its timer
            self._engaged_addr = addr
            self._engaged_t = now
            self._reengage_t = 0.0
        # Only treat a 0-HP read as "dead" once we've held this target a few
        # seconds - a freshly selected monster can read 0 HP before its HP
        # loads / the first hit lands, and we don't want to Esc it right away.
        if dead and now - self._engaged_t >= ENGAGE_GRACE:
            self._press_vk(VK_ESCAPE)       # drop the dead body (don't sit on it)
            self._engaged_addr = None
            self._reengage_t = 0.0
            self.note("target dead - Esc to clear it")
            return
        if ttype in self.wanted_types:      # alive and one we pulled: keep swinging
            if now - self._reengage_t >= REENGAGE_EVERY:
                self._reengage_t = now
                self._press_vk(self.attack_key)

    def _refresh_anchor(self):
        """Follow mode: move the hunt zone's centre onto the character we're
        anchored to, read live from memory (nearest matching creature id). Keeps
        the last known centre while the anchor is out of our client's range."""
        if not self.anchor_mode or self.reader is None:
            return
        now = time.monotonic()
        if now - self._anchor_t < ANCHOR_REFRESH:
            return
        self._anchor_t = now
        try:
            players = self.reader.players_near()
        except Exception:
            return
        hit = next((info for _, info in players
                    if ((info.get("cid") or 0) & 0xFFFFFFFF) == self.anchor_cid), None)
        if hit and hit.get("pos"):
            self.zone_center = (float(hit["pos"][0]), float(hit["pos"][1]))
            self._anchor_seen = True
            if self._anchor_lost:
                self._anchor_lost = False
                self.note("found the character again - following")
            try:
                r.geowalk_zone_center.set(self.zone_center)  # for the Follow map
            except Exception:
                pass
        elif self._anchor_seen and not self._anchor_lost:
            self._anchor_lost = True
            self.note("can't see the character (out of range) - holding the last spot")

    def _zone_distance(self, pos=None):
        """How far we are from the hunt zone's centre (memory position unless
        `pos` is given), or None if not in a zone / position unknown."""
        if not (self.zone_mode and self.zone_center and self.zone_radius):
            return None
        if pos is None:
            if self.reader is None:
                return None
            try:
                pos = self.reader.location()
            except Exception:
                return None
            if pos is None:
                return None
        return math.dist(pos[:2], self.zone_center)

    def _toggle_auto_hunt(self):
        """Press Z (the game's Auto Hunt on/off), posted if the game isn't in
        front. True if pressed."""
        if not self._can_move():
            return False
        self.release_all()
        self._press_vk(AUTO_HUNT_VK)
        return True

    def _out_of_zone(self, dist):
        return dist is not None and dist > self.zone_radius + ZONE_OUT_MARGIN

    def _drop_target(self):
        """Esc off the current target (posted if the game isn't in front)."""
        if not self._can_move():
            return False
        self._press_vk(VK_ESCAPE)
        self._engaged_addr = None
        self._return_esc_t = time.monotonic()
        return True

    def _start_return(self, dist):
        """Dragged too far out: Auto Hunt off (Z), the target dropped (Esc - Spam
        would otherwise keep fighting it), then walk back in."""
        self.returning = True
        self._engaged_addr = None
        self._hunt_off = self._toggle_auto_hunt()
        time.sleep(0.1)
        dropped = self._drop_target()
        self.note(f"out of the zone ({dist - self.zone_radius:.0f} units past its edge) - "
                  f"{'Auto Hunt off (Z), ' if self._hunt_off else ''}"
                  f"{'target dropped (Esc), ' if dropped else ''}walking back in")

    def _end_return(self, dist):
        """Back inside the zone: Auto Hunt on again (Z) if we turned it off."""
        self.returning = False
        if self._hunt_off and self._toggle_auto_hunt():
            self._hunt_off = False
            self.note(f"back inside the zone ({dist:.0f} units from the centre) - Auto Hunt on (Z)")
        else:
            self.note(f"back inside the zone ({dist:.0f} units from the centre)")

    def wait_until_free(self):
        """Hold still while there's a fight (or the game isn't in front);
        True if we had to wait (then where we are must be read again). In a
        hunt zone, a fight that has carried us out of it ends the wait: we
        drop the target and walk back in."""
        if self._can_move():
            return False
        self.release_all()
        waited_for = "the fight to end" if self._in_fight() else "the helper"
        self.note(f"waiting for {waited_for}...")
        free_since = None
        while True:
            self.check()
            if not self.returning:
                dist = self._zone_distance()
                if self._out_of_zone(dist):
                    self._start_return(dist)
                    return True
            if self._can_move():
                free_since = free_since or time.monotonic()
                if time.monotonic() - free_since >= FIGHT_GRACE:
                    self.note("free again - reading where we are")
                    return True
            else:
                free_since = None
                self._tend_fight()   # keep swinging; Esc off a corpse
            time.sleep(0.2)

    def command(self, text):
        """Type a chat command (keys let go first). True if it was typed."""
        self.release_all()
        lock = self.typing_lock
        if lock is not None and not lock.acquire(timeout=5):
            return False
        try:
            if not self.can_act():
                return False
            type_loc(text)
            return True
        finally:
            if lock is not None:
                lock.release()

    def _open_reader(self):
        """Open the memory reader for this game, if we can. It gives the exact
        position instantly and silently - no /loc to type, no stopping to read
        it, and it works where /loc stays quiet (inside Replica). Needs the
        helper to run elevated; if anything's off (not elevated, client patched
        past what it can re-derive) we just fall back to typing /loc."""
        try:
            import l2_reader
        except Exception as e:
            self.note(f"position: using /loc (no memory reader: {e})")
            return
        try:
            reader = l2_reader.Reader(r._window_pid(self.game))
            reader.open()
            reader.setup()
        except Exception as e:
            self.note(f"position: using /loc (memory reader off: {e})")
            return
        self.reader = reader
        self.note("position: read straight from memory - chain "
                  + " -> ".join("0x%X" % o for o in reader.chain)
                  + f", field 0x{reader.pos_off:X}"
                  + ("" if reader.pos_confirmed else " (unconfirmed by GetLocation)"))

    def read_loc(self):
        """Where we are, as (x, y, z). Straight from the game's memory when the
        reader is up (instant, silent - no need to stop walking or open the
        chat, and it works where /loc doesn't); otherwise /loc is typed and
        read back from the system window (W is let go first, or the keys would
        type letters instead of walking)."""
        if self.reader is not None:
            try:
                loc = self.reader.location()
            except Exception as e:
                self.note(f"memory read failed ({e}) - back to /loc")
                self.reader.close()
                self.reader = None
            else:
                if loc is not None:
                    found = (int(round(loc[0])), int(round(loc[1])), int(round(loc[2])))
                    if self.rec is not None:
                        self.rec.event(t=time.monotonic(), loc=list(found))
                    return found
                # not in the world yet (loading, mid-teleport): try /loc this once.
        if self.engine is None:
            self.engine = r.create_ocr_engine()
        was_walking = "W" in self.held
        typed = time.monotonic()  # (W let go: we stand where /loc says from now on)
        if not self.command("/loc"):
            return None
        time.sleep(0.7)  # the new line takes a moment to show
        found = read_loc_line(self.game, self.engine)
        if self.rec is not None and found:
            self.rec.event(t=typed, loc=list(found[:3]))
        if was_walking and self.can_act():
            self.key("W", True)
        return found[:3] if found else None

    def bumped_into(self, loc, z):
        """Blocked at loc: mark what's ahead (the way we're moving) as an
        obstacle and step back."""
        if self.camera is not None:
            a = math.radians(self.camera)
            self.geo.block(loc[0] + math.cos(a) * BLOCK_AHEAD, loc[1] - math.sin(a) * BLOCK_AHEAD, z)
        self.release_all()
        if self._can_move():
            self.key("S", True)
            time.sleep(BACK_OFF)
            self.key("S", False)

    # -- the walk
    def run(self):
        try:
            self._open_reader()
            self._run()
        except Stop as e:
            self.note(f"stopped: {e}")
        except Exception:
            import traceback
            self.note("ERROR:\n" + traceback.format_exc())
        finally:
            self.release_all()
            if self._hunt_off and self._toggle_auto_hunt():  # we turned it off: leave it as we found it
                self._hunt_off = False
                self.note("walk ended while walking back - Auto Hunt on again (Z)")
            try:
                r.geowalk_zone_center.set(None)  # the Hunt Zone map falls back to your position
            except Exception:
                pass
            self.note(f"reached {self.reached} goals, stuck {self.stuck} times")
            if self.reader is not None:
                self.reader.close()
                self.reader = None

    def _step_out(self, pos, z, toward):
        """Standing on a cell the geodata opens only some ways (a wall's or
        a ledge's edge - the game won't let us leave it any other way): a
        point STEP_OUT units off the way it's open nearest the way to toward,
        or None (open all round, or no way out)."""
        if z is None:
            return None
        try:
            reg = self.geo.region(*pos)
            _, n = reg.layer_at(*reg.cell_of(*pos), z)
        except Exception:
            return None
        if n == 15:
            return None
        want = math.degrees(math.atan2(-(toward[1] - pos[1]), toward[0] - pos[0])) % 360
        ways = [a for a in range(0, 360, 15)
                if S._free_along(self.geo, pos[0], pos[1], z, a, STEP_OUT, entry=False) >= STEP_OUT]
        if not ways:
            return None
        a = math.radians(min(ways, key=lambda w: abs(M.angle_diff(w, want))))
        return pos[0] + math.cos(a) * STEP_OUT, pos[1] - math.sin(a) * STEP_OUT

    def _next_stop_possible(self, i):
        """Is there a spot after spot i (round and round: always)?"""
        return self.loop or i + 1 < len(self.stops)

    def _unstick(self, pos, z=None):
        """Wedged on an 8-way strafe: scan the geodata all around and STRAFE
        toward the roomiest direction (a combo, cam0 + offset) to get clear.
        No camera turn - the 8-way heading (cam0) must stay as calibrated."""
        self.release_all()
        self._wasd_keys = set()
        self._stuck_tries += 1
        # Where is there most room? (else just back off, opposite our heading.)
        best = (self.camera + 180) % 360 if self.camera is not None else None
        free = None
        if z is not None and self._geo_here:
            try:
                dirs = [j * 22.5 for j in range(16)]
                free = {a: S._free_along(self.geo, pos[0], pos[1], z, a, 240, entry=False) for a in dirs}
                best = max(free, key=lambda a: free[a])
            except Exception:
                free = None
        room = f" ({free[best]:.0f}u)" if free and best in free else ""
        self.note(f"stuck at {pos[0]:.0f},{pos[1]:.0f} - strafing toward the roomiest way {best}{room}"
                  if best is not None else f"stuck at {pos[0]:.0f},{pos[1]:.0f}")
        if best is not None and self.cam0 is not None:
            off, combo = min(WASD_COMBOS, key=lambda c: abs(M.angle_diff(c[0], M.angle_diff(best, self.cam0))))
            for k in combo:
                self.key(k, True)
            time.sleep(min(0.4 + 0.2 * self._stuck_tries, 1.2))
            for k in combo:
                self.key(k, False)
        self._wasd_keys = set()
        self._wasd_pos0, self._wasd_t0 = None, None
        self._stuck_pos, self._stuck_t = list(pos), time.monotonic()

    def _clear_to(self, pos, z, p):
        """True if the straight line from pos to world point p is walkable by
        the geodata - no wall, steep drop (a ledge above lower ground) or
        learned obstacle between. Used to decide whether to head straight for a
        breadcrumb or to plan a route round it."""
        if z is None:
            return True
        d = math.dist(pos[:2], p[:2])
        if d < 1e-6:
            return True
        a = math.degrees(math.atan2(-(p[1] - pos[1]), p[0] - pos[0])) % 360
        return S._free_along(self.geo, pos[0], pos[1], z, a, int(d) + S.RAY_STEP, entry=False) >= d - 16

    def _pick_wanted(self, near, pos, z):
        """From nearby wanted monsters (nearest first, as `nearby` gives them),
        choose which to head for. Skip any more than MAX_HUNT_DZ above or below
        us - a mob on another floor or atop a cliff that Auto Hunt can't reach.
        Of those on our level, prefer the nearest that's also reachable in a
        straight walkable line (geodata + learned obstacles, via _clear_to); if
        none is straight-line clear, take the nearest on our level anyway and
        let the route planner steer round the walls. Returns (dist, info) or
        None when every nearby wanted mob is on another level."""
        level = []
        for dist, info in near:
            mp = info.get("pos")
            if z is not None and mp is not None and len(mp) > 2 and mp[2] is not None \
                    and abs(float(mp[2]) - z) > MAX_HUNT_DZ:
                continue
            level.append((dist, info, mp))
        if not level:
            return None
        for dist, info, mp in level:
            if mp is None or self._clear_to(pos, z, mp):
                return (dist, info)
        return (level[0][0], level[0][1])

    def _wanted_near(self, pos, z):
        """Position of the nearest reachable wanted monster within HUNT_DETOUR
        of pos, or None (used to divert off a path to a monster, then carry on)."""
        if not (self.wanted_types and self.reader is not None):
            return None
        try:
            near = self.reader.nearby(origin=tuple(pos[:2]), radius=HUNT_DETOUR, types=self.wanted_types)
        except Exception:
            return None
        pick = self._pick_wanted(near, pos, z)
        return tuple(pick[1]["pos"][:2]) if pick else None

    def _start_here(self):
        """Read /loc until it works. Returns (x, y, z), or None if there's no
        geodata for this place."""
        for _ in range(5):
            self.check()
            self.wait_until_free()
            loc = self.read_loc()
            if loc is not None and loc[2] is not None:
                if not os.path.exists(os.path.join(G.GEO_DIR, "%d_%d.l2j" % G.region_of(*loc[:2]))):
                    if self.path_mode:
                        self.note(f"at {loc}: no geodata here - following the recorded path without the wall sensor")
                        return loc
                    self.note(f"at {loc}: no geodata for region {G.region_of(*loc[:2])} - can't walk here")
                    return None
                return loc
            time.sleep(0.5)
        self.note("couldn't read /loc from the system window")
        return None

    def _run(self):
        loc = self._start_here()
        if loc is None:
            return
        pos, last_loc, last_loc_t, z = [float(loc[0]), float(loc[1])], loc, time.monotonic(), loc[2]
        seen_locs = {tuple(loc[:2])}
        jumps = []  # far-off /loc readings (spot, time) waiting to be confirmed
        good_t = last_loc_t  # when the last believed /loc was read
        self.note(f"start at {loc} (region {G.region_of(*loc[:2])})")
        if self.anchor_mode:
            self._anchor_t = 0.0
            self._refresh_anchor()  # centre on the followed character straight away
        if self.zone_mode and self.zone_center is None:
            self.zone_center = (float(loc[0]), float(loc[1]))
            try:
                r.geowalk_zone_center.set(self.zone_center)  # for the Hunt Zone / Follow map
            except Exception:
                pass
        if self.anchor_mode:
            self.note(f"follow: hunting within {self.zone_radius:.0f} units of the chosen character")
        elif self.zone_mode:
            self.note(f"hunt zone: roaming within {self.zone_radius:.0f} units of "
                      f"{self.zone_center[0]:.0f},{self.zone_center[1]:.0f}")
        self.camera = None  # the way we're moving (cam0 + combo offset); set once cam0 is calibrated
        visited, path, goal = [], None, None
        stop_i = 0  # which of self.stops we're heading for

        # Floor heights of waypoints from the floor-following search: a leg
        # is planned at the height halfway (on a ramp over another floor,
        # the floor nearest our own height can be the one underneath).
        heights = {}

        def route_to(dest):
            """Waypoints to dest: just dest when it's near, else a route over
            the geodata (l2_route) cut into waypoints. None: no way there."""
            if self.path_mode:
                return [tuple(dest)]  # a recorded trail: a straight hop to the next breadcrumb
            # Not too far: finely, at our own height - l2_route sees only a
            # region's main ground (wrong underground, e.g. Imperial Tomb).
            if math.dist(pos, dest) <= FINE_ROUTE:
                self.release_all()
                wps = None
                if z is not None and G.region_of(*pos) == G.region_of(*dest):
                    # Cell by cell, following the ground's height from one
                    # cell to the next: stairs and ramps between floors too.
                    reg, dest_z = self.geo.region(*pos), self.stop_z.get(tuple(dest))
                    cells = reg.path(pos, dest, z, max_nodes=FINE_NODES, goal_z=dest_z)
                    if cells is None and dest_z is not None:  # no floor that near its height
                        cells = reg.path(pos, dest, z, max_nodes=FINE_NODES)
                    if cells:
                        wps = [tuple(c[:2]) for c in cells[STAIR_EVERY::STAIR_EVERY]]
                        heights.update((tuple(c[:2]), c[2]) for c in cells[STAIR_EVERY::STAIR_EVERY])
                        heights[tuple(dest)] = cells[-1][2]
                if wps is None and math.dist(pos, dest) <= ROUTE_FROM:
                    return [dest]  # near (in another region): planned to on the way
                if wps is None:
                    path = self.geo.plan(pos, dest, z)
                    if path:
                        wps = [tuple(p) for p in path[1:]]
                if wps is not None:
                    if not wps or math.dist(wps[-1], dest) > 1:
                        wps.append(tuple(dest))
                    self.note(f"route to {dest[0]:.0f},{dest[1]:.0f}: planned finely,"
                              f" {sum(math.dist(a, b) for a, b in zip([pos] + wps, wps)):.0f} units,"
                              f" {len(wps)} waypoints")
                    return wps
            # Planned before from near here (a patrol's legs come round again)?
            kept = self.routes.get(_route_key(pos, dest))
            if kept:
                self.note(f"route to {dest[0]:.0f},{dest[1]:.0f}: as planned before, {len(kept)} waypoints")
                return [tuple(w) for w in kept]
            import l2_route
            self.release_all()  # planning a route takes a while: don't run on blind meanwhile
            self.note(f"planning a route to {dest[0]:.0f},{dest[1]:.0f} ({math.dist(pos, dest):.0f} units)...")
            points = l2_route.route(pos, dest, progress=None)
            if not points:
                self.note(f"no route to {dest[0]:.0f},{dest[1]:.0f} found on the geodata")
                return None
            wps = [p[:2] for p in l2_route.waypoints(points)] + [dest]
            self.note(f"route: {sum(math.dist(a[:2], b[:2]) for a, b in zip(points, points[1:])):.0f}"
                      f" units, {len(wps)} waypoints")
            self.routes[_route_key(pos, dest)] = [list(w) for w in wps]
            _save_routes(self.routes)
            if self.folder:
                try:
                    l2_route.draw(points, wps, os.path.join(self.folder, f"route_{stop_i + 1}.png"))
                except Exception:
                    pass
            return wps

        instant, arrived_t = 0, -10.0  # spots reached one right after another (no walking)
        route = []  # waypoints still ahead to the current stop (the last is the stop)
        if self.stops:
            # Round the spots in their order, starting with the nearest.
            first = min(range(len(self.stops)), key=lambda i: math.dist(pos, self.stops[i]))
            self.stops = self.stops[first:] + self.stops[:first]
            route = route_to(self.stops[0])
            if route is None:
                return
            goal = route[0]
            if len(self.stops) > 1:
                self.note(f"walking between {len(self.stops)} spots" + (", round and round" if self.loop else ""))
        speed, walk_since = 0.0, None
        next_report = 0.0
        no_path = 0  # spots skipped in a row for having no path to them
        skipped = 0  # waypoints skipped in a row for the same
        tight = None  # walls near where we are or head for (None: not worked out since the last /loc)
        odd_z = []  # /loc heights far off ours in a row (believed once 3 agree)
        wedged_at = None  # where we were last blocked (blocked there again: wedged)
        reread_for_no_path = False  # /loc read afresh for that already (since the last path)
        sensed_t = None  # since when a wall sensed right ahead (the geodata) holds us up
        replanned_t, replanned_at = 0.0, None  # when and where the path was last planned afresh for being out of sight
        sense_held_at, sense_off_until = None, 0.0  # where the geodata last held us up too long; it's off till

        def on_blocked(loc, how):
            """Blocked at loc (just read there): mark what's ahead as an
            obstacle and step back - or, blocked at the same spot again,
            wedged: try running out each way. The /loc we're at after it, or
            None (no way out)."""
            nonlocal wedged_at
            self.check()  # (turned off meanwhile: W let go - not a wall)
            if not self._can_move():  # busy or fighting - not a wall either
                return loc
            self.stuck += 1
            again = wedged_at is not None and math.dist(loc[:2], wedged_at) < 25
            wedged_at = tuple(loc[:2])
            if not again:
                self.note(f"BLOCKED at {loc} ({how}) - marked as an obstacle, stepping back, new path")
                self.bumped_into(loc, loc[2])
                return loc
            self.note(f"BLOCKED again at {loc} - wedged: strafing toward the roomiest way out")
            self._unstick([float(loc[0]), float(loc[1])], loc[2])
            wedged_at = None
            return loc

        def reread(why):
            """Let go of W and read /loc afresh: where we think we are may be
            wrong. False if it can't be read (or there's no geodata there)."""
            nonlocal pos, last_loc, last_loc_t, z, good_t, path, walk_since, jumps
            self.release_all()
            self.note(f"{why} - stopping to read where we are")
            loc = self._start_here()
            # Standing still, a fresh /loc says the same: one far off where we
            # can have got to is believed only once a second one agrees with it.
            for _ in range(3):
                if loc is None or math.dist(loc[:2], last_loc[:2]) <= \
                        MAX_SPEED * (time.monotonic() - good_t) + 500:
                    break
                again = self._start_here()
                if again is None or math.dist(again[:2], loc[:2]) <= 60:
                    break
                self.note(f"/loc read {loc}, then {again} - reading once more")
                loc = again
            if loc is None:
                return False
            pos, last_loc, last_loc_t, z = [float(loc[0]), float(loc[1])], loc, time.monotonic(), loc[2]
            good_t, jumps = last_loc_t, []
            seen_locs.add(tuple(loc[:2]))
            path, walk_since = None, None
            self.note(f"now at {loc}")
            return True

        while True:
            self.check()
            # A fight (or the game not in front), or low HP: hold still (or
            # sit), then start afresh from /loc.
            if self.wait_until_free():
                loc = self._start_here()
                if loc is None:
                    return
                pos, last_loc, last_loc_t, z = [float(loc[0]), float(loc[1])], loc, time.monotonic(), loc[2]
                good_t = last_loc_t
                seen_locs.add(tuple(loc[:2]))
                path, walk_since = None, None
                continue
            now = time.monotonic()
            # A recorded trail: the memory reader gives our exact spot for free,
            # so take it every step - breadcrumbs are close together and must
            # not be advanced on dead-reckoning drift. (/loc still runs on its
            # schedule below for speed, heading and the odometer.)
            if (self.path_mode or self.wasd) and self.reader is not None:
                try:
                    mloc = self.reader.location()
                except Exception:
                    mloc = None
                if mloc is not None:
                    pos[0], pos[1], z = float(mloc[0]), float(mloc[1]), float(mloc[2])
            # AI Hunt: let the external brain re-point the zone centre.
            if self._center_source is not None:
                try:
                    c = self._center_source()
                except Exception:
                    c = None
                if c:
                    self.zone_center = (float(c[0]), float(c[1]))
            # Follow: slide the zone's centre onto the character we're anchored to.
            if self.anchor_mode:
                self._refresh_anchor()
            # Hunt zone: dragged more than ZONE_OUT_MARGIN past its edge, Auto
            # Hunt goes off (Z) and we walk back toward the centre, ignoring
            # fights; inside the zone again, Auto Hunt goes back on (Z).
            if self.zone_mode and self.zone_center is not None:
                dist = self._zone_distance()
                if dist is None:
                    dist = self._zone_distance(pos)
                if dist is not None:
                    if not self.returning and self._out_of_zone(dist):
                        self._start_return(dist)
                        goal, path = self.zone_center, None
                    elif self.returning and dist <= self.zone_radius:
                        self._end_return(dist)
                        goal, path = None, None
                        self._follow_at = None
                        continue
                    elif self.returning:
                        if not self._hunt_off:  # Z couldn't be pressed (game not in front): try again
                            self._hunt_off = self._toggle_auto_hunt()
                        if now - self._return_esc_t >= ZONE_ESC_EVERY:
                            try:
                                if self.reader is not None and self.reader.has_target():
                                    self._drop_target()  # Spam's skills picked one up again
                            except Exception:
                                pass
                        if goal != self.zone_center:
                            goal, path = self.zone_center, None
                    elif self.anchor_mode and dist > self.zone_radius:
                        # Follow: outside the hunt circle around the character but
                        # not yet far enough for a hard return - path to them over
                        # the geodata (so we round walls instead of walking into
                        # them), re-planning whenever they move FOLLOW_REPLAN on.
                        # Auto Hunt stays on, so we still hunt on the way to them.
                        if self._follow_at is None or math.dist(self.zone_center, self._follow_at) > FOLLOW_REPLAN:
                            goal, path = self.zone_center, None
                            self._follow_at = self.zone_center
                    else:
                        self._follow_at = None
            # On a path with a wanted list: divert to the nearest wanted monster
            # near us, let Auto Hunt kill it, then carry on along the breadcrumbs.
            if (self.path_mode and self.wanted_types and self.reader is not None
                    and now - self._wanted_t > HUNT_CHECK):
                self._wanted_t = now
                mob = self._wanted_near(pos, z)
                if mob:
                    self._diverting, self._divert_goal = True, mob
                    goal, path = mob, [tuple(mob)]
                elif self._diverting:
                    self._diverting, self._divert_goal = False, None
                    goal, path = (route[0] if route else goal), None
            # Close to a wanted monster (on a path or in a hunt zone): target it
            # and attack - don't rely on the game's Auto Hunt grabbing any mob.
            if (self.path_mode or self.zone_mode) and self.wanted_types and self.attack_key \
                    and not self.returning:
                self._engage_wanted(pos)
            # Stuck on a path/WASD walk: pinned against something (a tree, rock
            # or statue the geodata lacks, a wall) and making no HEADWAY toward
            # where we're steering - even while scraping sideways along it. The
            # timer resets only on real progress toward the target, not on any
            # movement, so sliding along an obstacle no longer hides the stall.
            if (self.path_mode or self.wasd) and goal is not None and self._can_move():
                tgt = tuple(path[0]) if path else tuple(goal)
                d = math.dist(pos, tgt)
                if (self._stuck_pos is None or not self._was_free
                        or tgt != self._stuck_target
                        or d < self._stuck_best - STUCK_MOVE):
                    self._stuck_pos, self._stuck_t, self._stuck_tries = list(pos), now, 0
                    self._stuck_target, self._stuck_best = tgt, d
                elif now - self._stuck_t > STUCK_SECS:
                    # Pinned: mark what's right ahead (the way we're pushing) as
                    # an obstacle so the planner and the sensor both avoid it
                    # from now on, shuffle clear toward the roomiest way out,
                    # then plan a fresh route round it (not back into it).
                    if z is not None and self._geo_here:
                        self.bumped_into(pos, z)
                    self._unstick(pos, z)
                    path = None
                    self._stuck_pos = None  # re-anchor next tick
                    continue
                self._was_free = True
            else:
                self._was_free = False
            # Walking on a guess for too long (/loc not read, or not believed).
            if "W" in self.held and now - good_t > LOC_LOST:
                if not reread(f"no /loc for {now - good_t:.0f} s"):
                    return
                continue
            if goal is None:
                if self.zone_mode:
                    # Prefer the nearest wanted monster in the zone; otherwise
                    # roam to a random spot inside it (to find more as they wander in).
                    goal = None
                    if self.wanted_types and self.reader is not None:
                        try:
                            near = self.reader.nearby(origin=self.zone_center,
                                                      radius=self.zone_radius, types=self.wanted_types)
                        except Exception:
                            near = []
                        pick = self._pick_wanted(near, pos, z)
                        if pick:
                            goal = tuple(pick[1]["pos"][:2])
                            self.note(f"heading to a wanted monster (type {pick[1]['type']}) "
                                      f"{pick[0]:.0f} units off")
                    if goal is None:
                        goal = self.geo.zone_goal(self.zone_center, self.zone_radius, pos, z, visited)
                else:
                    goal = self.geo.random_goal(pos, z, visited)
                path = None
                if goal is None:
                    self.note("no new place to explore here - stopping")
                    return
            if path is None:
                if route:
                    # Waypoints we've already passed (e.g. a fight carried us on): skip them.
                    while len(route) > 1 and math.dist(pos, route[1]) < math.dist(route[0], route[1]):
                        route.pop(0)
                    goal = route[0]
                there = heights.get(tuple(goal))
                plan_z = z if there is None or z is None else (z + there) / 2
                # Always plan the way to the next point over the geodata, so the
                # route follows walkable ground round walls and drops and never
                # cuts straight across them. Only where there's no geodata at all
                # (e.g. inside Replica) do we head straight for it instead - the
                # planner returns a single straight hop anyway where the way is
                # clear, so this costs little between close breadcrumbs.
                if not self.path_mode or self._geo_here:
                    path = self.geo.plan(pos, goal, plan_z)
                    if path is None and self.path_mode and self._clear_to(pos, z, goal):
                        # The planner found nothing but the geodata says the
                        # straight line is walkable: head straight (don't stall).
                        path = [tuple(goal)]
                else:
                    path = [tuple(goal)]  # no geodata here: walk straight
                if not path:
                    if route and len(route) > 1:
                        self.note(f"no path to waypoint {goal[0]:.0f},{goal[1]:.0f} - the next one")
                        route.pop(0)
                        goal = route[0]
                        skipped += 1
                        # Several in a row: more likely we're not where we think
                        # - or (again after reading /loc) stuck where we are:
                        # the further waypoints won't do better, so the spot
                        # counts as out of reach.
                        if skipped >= SKIP_REREAD:
                            if reread_for_no_path:
                                route[:] = route[-1:]
                                goal = route[0]
                            else:
                                reread_for_no_path, skipped = True, 0
                                if not reread(f"no path to {SKIP_REREAD} waypoints in a row"):
                                    return
                        continue
                    self.note(f"no path to {goal[0]:.0f},{goal[1]:.0f} - another goal")
                    if self.stops:  # this spot can't be reached: on to the next one
                        no_path += 1
                        if no_path >= len(self.stops):  # none of them: are we where we think?
                            if reread_for_no_path:
                                self.note("still no path to any spot from here - stopping")
                                return
                            reread_for_no_path, no_path = True, 0
                            if not reread(f"no path to any spot from {pos[0]:.0f},{pos[1]:.0f}"):
                                return
                        if not self._next_stop_possible(stop_i):
                            return
                        stop_i = (stop_i + 1) % len(self.stops)
                        route = route_to(self.stops[stop_i])
                        if route is None:
                            return
                        goal = route[0]
                        continue
                    visited.append(tuple(goal))
                    goal = None
                    continue
                no_path, skipped, reread_for_no_path = 0, 0, False
                out = self._step_out(pos, z, path[0])
                if out is not None:  # (the path starts from the open cell nearest us)
                    path.insert(0, out)
                    self.note(f"standing on a cell open only some ways - stepping out to {out[0]:.0f},{out[1]:.0f} first")
                self.note(f"path to {goal[0]:.0f},{goal[1]:.0f}: {len(path)} points,"
                          f" {sum(math.dist(a, b) for a, b in zip([pos] + path, path)):.0f} units"
                          + (f" ({len(route)} waypoints left)" if route else ""))
                if self.folder:
                    try:
                        draw_plan(self.geo, pos, z, path, goal, visited,
                                  os.path.join(self.folder, f"plan_{len(visited):03d}.png"))
                    except Exception:
                        pass  # only a picture (e.g. a path over a region border)
            # A spot needn't be met exactly: near it (on its floor) is there.
            spot = self.stops[stop_i] if self.stops else None
            if spot and not self._diverting and math.dist(pos, spot) < self.arrive_near and (
                    z is None or spot not in self.stop_z or abs(z - self.stop_z[spot]) <= G.GOAL_Z_NEAR):
                goal, route = spot, []
            if not self._diverting and (math.dist(pos, goal) < ARRIVED
                                        or goal == spot and math.dist(pos, goal) < self.arrive_near):
                self.note(f"arrived at {goal[0]:.0f},{goal[1]:.0f}")
                self.reached += 1
                visited.append(tuple(goal))
                if route:
                    route.pop(0)
                    if route:
                        goal, path = route[0], None
                        continue
                if self.stops:
                    self.note(f"reached spot {stop_i + 1} of {len(self.stops)}")
                    # Spots right next to each other count as reached at once:
                    # a whole round of those without walking - nothing to patrol.
                    instant = instant + 1 if math.dist(pos, self.stops[stop_i]) < SPOT_NEAR and time.monotonic() - arrived_t < 1.0 else 0
                    arrived_t = time.monotonic()
                    if instant >= len(self.stops) and not self.path_mode:
                        self.release_all()
                        self.note(f"the spots are all within {SPOT_NEAR} units of each other - save them"
                                  " further apart (stopping)")
                        return
                    if not self._next_stop_possible(stop_i):
                        self.release_all()
                        self.note("reached the last spot")
                        return
                    stop_i = (stop_i + 1) % len(self.stops)
                    route = route_to(self.stops[stop_i])
                    if route is None:
                        self.release_all()
                        return
                    goal, path = route[0], None
                    continue
                self.release_all()
                goal, path = None, None
                continue
            # Steer at the path point at least LOOK_AHEAD away - of those we
            # can walk straight to (by the geodata): steering at one further
            # on cuts the corner, into what the path goes round.
            def in_sight(p):
                if z is None:
                    return True
                d = math.dist(pos, p)
                a = math.degrees(math.atan2(-(p[1] - pos[1]), p[0] - pos[0])) % 360
                return S._free_along(self.geo, pos[0], pos[1], z, a, int(d) + S.RAY_STEP, entry=False) >= d - 16

            # Advance the target point. Drop path[0] whenever the next point is
            # reachable in a straight walkable line (in_sight) and EITHER we're
            # already within LOOK_AHEAD of path[0] (the usual look-ahead) OR
            # we've drifted PAST it - we're now closer to path[1] than path[0]
            # is. In that second case steering back to path[0] would be a
            # backward hook (janky after a fight pulls us on, or a sideways
            # drift); instead we head on to the next point from where we are, so
            # the walk stays a straight line. The in_sight guard keeps this from
            # cutting a corner the path went round a wall for.
            while len(path) > 1 and in_sight(path[1]) and (
                    math.dist(pos, path[0]) < LOOK_AHEAD
                    or math.dist(pos, path[1]) < math.dist(path[0], path[1])):
                path.pop(0)
            # Off the path (a wall or a drop between us and it): plan a new one
            # from here over the geodata. On a trail too, wherever there's
            # geodata (so a breadcrumb we've drifted across a wall from gets
            # routed round, not walked into). (Not for its first point next to
            # us - the open cell it starts from, when we stand on a wall's edge
            # - nor again until we've moved.)
            if (not self.path_mode or self._geo_here) \
                    and math.dist(pos, path[0]) > OPEN_NEAR * G.CELL + 4 and not in_sight(path[0]) \
                    and now - replanned_t > REPLAN_EVERY \
                    and (replanned_at is None or math.dist(pos, replanned_at) > 48):
                replanned_t, replanned_at = now, tuple(pos)
                path = None
                continue
            tx, ty = path[0]
            want = math.degrees(math.atan2(-(ty - pos[1]), tx - pos[0])) % 360  # map angle
            # 8-way WASD steering on a calibrated heading - keyboard + geodata
            # only (no minimap, no mouse). cam0 is the world angle W walks; each
            # combo moves at cam0 + its fixed offset (0/45/.../315). We can't
            # turn the camera from the background, so cam0 stays constant once
            # known - measured ONLY from clean, full-speed moves (a blocked /
            # sliding move is slower, so it can't corrupt the heading).
            if self._wasd_pos0 is not None and self._wasd_t0 is not None:
                moved = math.dist(pos, self._wasd_pos0)
                dt = now - self._wasd_t0
                if moved >= WASD_LEARN_MOVE and dt > 0.05:
                    speed = moved / dt
                    self._top_speed = max(self._top_speed, speed)
                    if speed >= CLEAN_MIN and speed >= 0.6 * self._top_speed:
                        mh = math.degrees(math.atan2(-(pos[1] - self._wasd_pos0[1]),
                                                     pos[0] - self._wasd_pos0[0])) % 360
                        obs = (mh - self._wasd_off) % 360  # back out the combo offset -> cam0
                        self.cam0 = obs if self.cam0 is None \
                            else (self.cam0 + 0.4 * M.angle_diff(obs, self.cam0)) % 360
                    self._wasd_pos0, self._wasd_t0 = list(pos), now
            # Before cam0 is known: cycle combos until one actually moves us
            # (calibration, even if some ways are blocked). After: blend the two
            # 45-degree combos that bracket the wanted bearing, so a heading
            # between the eight WASD directions comes out as a steady straight
            # line rather than the zigzag a single nearest combo gives.
            if self.cam0 is None:
                if now - self._calib_t > 0.8:
                    self._calib_i = (self._calib_i + 1) % len(WASD_COMBOS)
                    self._calib_t = now
                off, combo = WASD_COMBOS[self._calib_i]
            else:
                # Where the bearing sits between the two combos i0 (below) and
                # i1 (above), as a fraction 0..1. The two are adjacent on the
                # circle, so they share one key (held right through) and differ
                # by one, which we toggle. We spend a frac share of the ticks on
                # i1 and the rest on i0, error-diffused so the toggled ticks are
                # spread evenly - the time-average heading lands on the bearing.
                rel = M.angle_diff(want, self.cam0) % 360
                idx = rel / 45.0
                i0 = int(idx) % len(WASD_COMBOS)
                i1 = (i0 + 1) % len(WASD_COMBOS)
                frac = idx - int(idx)
                self._blend_acc += frac
                if self._blend_acc >= 1.0:
                    self._blend_acc -= 1.0
                    off, combo = WASD_COMBOS[i1]
                else:
                    off, combo = WASD_COMBOS[i0]
                self.camera = (self.cam0 + off) % 360  # the way we're really moving this tick (for the sensor)
            keys = set(combo)
            for k in ("W", "A", "S", "D"):
                if (k in keys) != (k in self.held):
                    self.key(k, k in keys)
            if keys != self._wasd_keys or self._wasd_off != off:
                self._wasd_keys, self._wasd_off = keys, off
                self._wasd_pos0, self._wasd_t0 = list(pos), now
            if keys and walk_since is None:
                walk_since = now
            elif not keys:
                walk_since = None
            self._resend_held()  # background: keep the held keys registering (autorepeat)
            time.sleep(0.12)
            dt = time.monotonic() - now
            # Between /loc reads the memory reader (above) gives our exact spot
            # every loop; only if it's momentarily down do we run the position on
            # roughly by our heading and speed until the next /loc corrects it.
            if "W" in self.held and speed > 0 and self.camera is not None:
                a = math.radians(self.camera)
                pos[0] += math.cos(a) * speed * dt
                pos[1] -= math.sin(a) * speed * dt
            # A known wall right ahead (the geodata, learned obstacles): don't
            # walk into it - stand, turn to the path, walk on once it's clear.
            # (On the odometer's position, or on the guess between /locs - a stop
            # for nothing costs a turn, and SENSE_WAIT later a fresh /loc.)
            # (And a little to each side: our heading is a few degrees off at
            # times, and turning walks a curve.)
            # (Held up here twice already: it may see a wall the game lets us
            # past - off a while, the bumper alone then.)
            # The geodata wall sensor runs wherever there IS geodata - in every
            # mode, recorded paths and trails included - and only switches off
            # where the region has none (e.g. inside Replica), so it never
            # invents walls there.
            reg_key = G.region_of(pos[0], pos[1])
            if reg_key != self._geo_region:
                self._geo_region = reg_key
                self._geo_here = os.path.exists(os.path.join(G.GEO_DIR, "%d_%d.l2j" % reg_key))
            # Forward collision sensor: the way we're really heading is where the
            # character looks (mouse) or cam0, our measured travel heading (WASD -
            # self.camera tracks it). Both: stop before a wall ahead and reroute,
            # rather than bumping it. In open field it never fires, so the smooth
            # run is untouched; it only bites near real geodata walls.
            sense_dir = self.camera
            ahead = min([S._free_along(self.geo, pos[0], pos[1], z, sense_dir, SENSE_STOP + 16, entry=False)]
                        + [S._free_along(self.geo, pos[0], pos[1], z, sense_dir + side, SENSE_SIDE[1] + 8,
                                         entry=False) * SENSE_STOP / SENSE_SIDE[1]
                           for side in (-SENSE_SIDE[0], SENSE_SIDE[0])]) \
                if z is not None and sense_dir is not None \
                and now >= sense_off_until and self._geo_here else None
            if ahead is not None and ahead < SENSE_STOP:
                for k in ("W", "A", "S", "D"):
                    if k in self.held:
                        self.key(k, False)
                self._wasd_keys = set()
                if sensed_t is None:
                    sensed_t = now
                    self.note(f"wall {ahead:.0f} units ahead in the geodata (at {pos[0]:.0f},{pos[1]:.0f},"
                              f" heading {sense_dir:.0f}) - stopped, rerouting")
                    # Reroute round it now: plan a geodata path to the breadcrumb
                    # instead of standing there (or walking through). If there's
                    # a way round, follow it and carry on.
                    if self._geo_here and goal is not None and z is not None:
                        detour = self.geo.plan(pos, goal, z)
                        if detour and len(detour) > 1:
                            path, sensed_t = detour, None
                            self.note(f"routing round the wall to {goal[0]:.0f},{goal[1]:.0f}"
                                      f" ({len(detour)} pts)")
            else:
                sensed_t = None
                # Look much farther ahead along our heading: if a wall is coming
                # up in our path, plan round it NOW (while still moving) so we
                # curve away in advance instead of driving into it and wedging.
                if self._geo_here and z is not None and sense_dir is not None \
                        and goal is not None and now >= sense_off_until \
                        and now - replanned_t > REPLAN_EVERY:
                    far = S._free_along(self.geo, pos[0], pos[1], z, sense_dir, LOOK_AHEAD, entry=False)
                    if far < LOOK_AHEAD - 16:
                        detour = self.geo.plan(pos, goal, z)
                        if detour and len(detour) > 1:
                            path, replanned_t = detour, now
                            self.note(f"wall ~{far:.0f} units ahead - routing round it in advance"
                                      f" ({len(detour)} pts)")
            if sensed_t and now - sensed_t > SENSE_WAIT:
                sensed_t, last_loc_t, path = None, 0.0, None  # held up too long: where are we really?
                if sense_held_at is not None and math.dist(pos, sense_held_at) < SENSE_SAME:
                    sense_off_until, sense_held_at = now + SENSE_OFF, None
                    self.note(f"held up by the geodata here again - walking on without it for {SENSE_OFF:.0f} s")
                else:
                    sense_held_at = tuple(pos)

            # /loc now and then: the true position, our real direction and speed.
            # Sooner where walls are near (corridors, doorways): between
            # readings we steer on a guess, and there it needn't be far off.
            if tight is None:
                tight = min(self.geo.room(pos, z), self.geo.room(path[0], z) if path else ROOM_MAX) < TIGHT_ROOM
            every = LOC_EVERY_TIGHT if tight else LOC_EVERY
            if time.monotonic() - last_loc_t >= every and self.can_act():
                tight = None  # (worked out again from the new reading)
                walking = "W" in self.held
                loc = self.read_loc()
                t_loc = time.monotonic()
                if loc is not None and loc[2] is None:
                    loc = (loc[0], loc[1], z)  # the height was cut off: keep the last one
                # A height far off the last one: misread (digits lost: "-3"
                # for "-3,192") - kept as the last, unless 3 readings agree on it.
                if loc is not None and z is not None and abs(loc[2] - z) > Z_JUMP:
                    odd_z.append(loc[2])
                    if len(odd_z) >= 3 and max(odd_z[-3:]) - min(odd_z[-3:]) <= Z_JUMP:
                        odd_z = []
                    else:
                        loc = (loc[0], loc[1], z)
                elif loc is not None:
                    odd_z = []
                # An older line read again (the new one not shown yet): the very
                # same spot as an earlier reading - other than the last - is stale.
                if loc is not None and loc[:2] in seen_locs and loc[:2] != tuple(last_loc[:2]):
                    self.note(f"/loc read an old line {loc} - ignored")
                    loc = None
                # Further than we can have run since the last reading we
                # believed: believed only once 3 /loc checks in a row make a
                # believable track of their own (a real jump - a teleport, or
                # Auto Hunt carrying us off - then walking on from there).
                def reachable(a, b, seconds):
                    return math.dist(a, b) <= MAX_SPEED * max(1.0, seconds) + 100

                if loc is not None and not reachable(loc[:2], last_loc[:2], t_loc - good_t):
                    if jumps and reachable(loc[:2], jumps[-1][0], t_loc - jumps[-1][1]):
                        jumps.append((loc[:2], t_loc))
                    else:
                        jumps = [(loc[:2], t_loc)]
                    if len(jumps) >= 3:
                        self.note(f"/loc jumped to {loc} - 3 checks in a row agree, believed")
                        jumps = []
                        path = None
                        good_t = t_loc  # (no speed or direction from a jump)
                        last_loc = loc
                    else:
                        self.note(f"/loc read {loc} - too far to be true, ignored")
                        loc = None
                elif loc is not None:
                    jumps = []
                if loc is not None:
                    moved = math.dist(loc[:2], last_loc[:2])
                    if walking and 40 <= moved and t_loc - good_t < 2 * LOC_EVERY + 2 \
                            and reachable(loc[:2], last_loc[:2], t_loc - good_t):
                        v = moved / max(0.5, t_loc - good_t)
                        speed = 0.6 * speed + 0.4 * v if speed else v
                    if math.dist(pos, loc[:2]) > 250:
                        path = None  # far off the estimate: plan again from the true spot
                    pos, z = [float(loc[0]), float(loc[1])], loc[2]
                    if walking and moved < 25 and walk_since and t_loc - walk_since > 2:
                        out = on_blocked(loc, "/loc unchanged")
                        if out is None:
                            return
                        if out is not loc:  # (ran out of a wedge)
                            loc = out
                            pos, z, t_loc = [float(loc[0]), float(loc[1])], loc[2], time.monotonic()
                        path = None
                    last_loc, last_loc_t, good_t = loc, t_loc, t_loc
                    seen_locs.add(tuple(loc[:2]))
                else:
                    last_loc_t = t_loc
            if time.monotonic() >= next_report:
                next_report = time.monotonic() + 5
                heading = f"{self.camera:.0f}" if self.camera is not None else "?"
                self.note(f"at {pos[0]:.0f},{pos[1]:.0f}  goal {goal[0]:.0f},{goal[1]:.0f}"
                          f" ({math.dist(pos, goal):.0f} away)  heading {heading}  want {want:.0f}"
                          f"  speed {speed:.0f}/s  walking {'W' in self.held}")


def _cli_record(args):
    """record <character> [path name]: drop breadcrumbs as you walk, Esc to finish."""
    import threading
    name = args[0] if args else "Tatae"
    path_name = args[1] if len(args) > 1 else time.strftime("path_%H%M%S")
    game = find_game(name)
    if not game:
        print(f"no open game window is known as {name}")
        return
    if not ctypes.windll.shell32.IsUserAnAdmin():
        print("not running as administrator - can't read the game's memory.")
        return
    stop = threading.Event()
    print(f"recording path '{path_name}' for {name} - walk it, press Esc in the game to finish.")
    pts = record_path(game, stop, esc_stops=True)
    if pts:
        print(f"saved {len(pts)} breadcrumbs to {save_path(path_name, pts)}")
    else:
        print("nothing recorded")


def _cli_walk(args):
    """walk <character> <path name> [minutes] [wasd]: walk a saved path, looping.
    Add 'wasd' to steer with the keyboard only (no mouse turns)."""
    import threading
    wasd = "wasd" in args
    args = [a for a in args if a != "wasd"]
    name = args[0] if args else "Tatae"
    path_name = args[1] if len(args) > 1 else None
    minutes = float(args[2]) if len(args) > 2 else 30.0
    pts = load_path(path_name) if path_name else None
    if not pts:
        print(f"no saved path '{path_name}' (have: {', '.join(list_paths()) or 'none'})")
        return
    game = find_game(name)
    if not game:
        print(f"no open game window is known as {name}")
        return
    if not ctypes.windll.shell32.IsUserAnAdmin():
        print("not running as administrator - the game would ignore the keys.")
        return
    r.switch_to_game(game)
    time.sleep(0.8)
    stop = threading.Event()
    threading.Timer(minutes * 60, stop.set).start()
    print(f"walking path '{path_name}' ({len(pts)} breadcrumbs) for up to {minutes:g} min"
          f"{' - WASD steering' if wasd else ''} - Esc to stop.")
    GeoWalker(game, stop, esc_stops=True, note=print, path=pts, loop=True, wasd=wasd).run()
    stop.set()


def main():
    import threading
    if sys.argv[1:2] == ["record"]:
        return _cli_record(sys.argv[2:])
    if sys.argv[1:2] == ["walk"]:
        return _cli_walk(sys.argv[2:])
    name = sys.argv[1] if len(sys.argv) > 1 else "Tatae"
    minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
    goal = tuple(float(v) for v in sys.argv[3].split(",")) if len(sys.argv) > 3 else None
    folder = os.path.join(r.CAPTURE_DIR, "geonav", f"{name}_{time.strftime('%Y-%m-%d_%H-%M-%S')}")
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
    time.sleep(0.8)
    stop = threading.Event()
    threading.Timer(minutes * 60, stop.set).start()
    GeoWalker(game, stop, esc_stops=True, note=note, folder=folder, goal=goal).run()
    stop.set()


def draw_plan(geo, pos, z, path, goal, visited, out):
    """The planned path on the geodata map round us (north up)."""
    reg = geo.region(*pos)
    cx, cy = reg.cell_of(*pos)
    pts = [reg.cell_of(*p) for p in [pos] + list(path)]
    xs = [p[0] for p in pts] + [reg.cell_of(*goal)[0]]
    ys = [p[1] for p in pts] + [reg.cell_of(*goal)[1]]
    x0, y0 = max(0, min(xs) - 80), max(0, min(ys) - 80)
    x1, y1 = min(G.REGION_CELLS, max(xs) + 80), min(G.REGION_CELLS, max(ys) + 80)
    im = reg.picture(scale=1).crop((x0, y0, x1, y1)).resize(((x1 - x0) * 2, (y1 - y0) * 2), Image.NEAREST)
    d = ImageDraw.Draw(im)
    d.line([((p[0] - x0) * 2, (p[1] - y0) * 2) for p in pts], fill=(60, 255, 80), width=3)
    sx, sy = (pts[0][0] - x0) * 2, (pts[0][1] - y0) * 2
    d.ellipse([sx - 6, sy - 6, sx + 6, sy + 6], outline=(255, 255, 0), width=3)
    im.save(out)



if __name__ == "__main__":
    main()
