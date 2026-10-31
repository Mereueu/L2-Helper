"""Walk by the geodata: plan paths round trees, rocks and walls before
reaching them, and follow them.

    py -3.14 l2_geonav.py <character name> [minutes] [goal x,y]     (as administrator)

- Where am I: /loc typed into the chat every few seconds, read from the
  system-message window ("Current location: x / y / z"); in between, the
  position runs on with the walking direction and speed.
- The path: A* on the geodata (l2_geodata) from here to the goal, keeping
  away from trees and walls, then straightened wherever the way is clear (soft
  curves).
- Driving: W, steered with right-button drags towards the next path point.
  Each /loc also shows which way we really walked - that corrects the
  camera's direction (the minimap's cone is unreliable outdoors).
- Goal: the given x,y; or exploring - a new reachable point 1500-3000 units
  away, away from where we've been.
- Stuck (the position doesn't change while walking): W, A, S, D in turn, then
  a new path.
- A fight (Auto Hunt has a target): hold still, no /loc; after it, read
  /loc again and plan from there. In L2 Helper this is the AUTO WALK button.
No left clicks. Esc stops it (from the command line). Log and pictures:
Capture\\geonav\\<name>_<time>\\.
"""
import asyncio
import ctypes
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
from l2_recorder import find_game  # noqa: E402
from l2_replay import VK  # noqa: E402

VK_ESCAPE, VK_RETURN = 0x1B, 0x0D
PER_DEG = -5.67  # mouse counts per degree of camera turn (measured on Tatae)
LOC_EVERY = 3.0  # seconds between /loc readings while walking
LOOK_AHEAD = 160  # world units: steer at the path point this far ahead
ARRIVED = 150  # world units from the goal: there (closer, the direction to it flips about)
CLEARANCE = 3  # cells: keep this far from trees and walls where possible
SLOPE_FREE = 8  # height change per cell (16 units) that costs nothing extra (~27 degrees)
SLOPE_COST = 6  # extra cost of steeper ground, growing with the square of the slope
TURN_GAIN, TURN_MAX = 0.35, 30  # soft steering (share of the error, counts per step)
STEER_SMOOTH = 0.35
WALK_TURN = 40  # degrees off: stop walking while turning
EXPLORE_RANGE = (1500, 3000)  # world units to the next exploring goal
ROUTE_FROM = 3000  # a goal further than this: plan a route of waypoints first (l2_route)
SEARCH_MARGIN = 120  # cells round start and goal the path search may use
TURN_SPOT = (0.5, 0.25)  # where the right-button drag starts (share of the view)
LOC_RE = re.compile(r"Current\s*location\s*[:;.]?\s*(-?\d[\d,.]*)\s*/\s*(-?\d[\d,.]*)(?:\s*/\s*(-?\d[\d,.]*))?",
                    re.I)
MAX_SPEED = 300  # world units per second: a /loc further off than this is misread
FIGHT_GRACE = 1.5  # seconds after a fight (target gone) before walking on
user32 = ctypes.windll.user32


class Stop(Exception):
    pass


def num(text):
    return int(text.replace(",", "").replace(".", ""))


def type_loc():
    """Type /loc into the chat of the game in front (Enter, /loc, Enter)."""
    r.press_key(VK_RETURN)
    time.sleep(0.15)
    r.type_text("/loc")
    r.press_key(VK_RETURN)


# "15,472 / 142,880 / -2,688" (the height may be missing - wrapped to the next line)
COORD_RE = re.compile(r"(-?\d{1,3}(?:,\d{3})+|-?\d{2,6})\s*/\s*(-?\d{1,3}(?:,\d{3})+|-?\d{2,6})"
                      r"\s*/\s*(-?\d{1,3}(?:,\d{3})*|-?\d{1,6})?")
NEAR_RE = re.compile(r"^\s*\(?\s*Near\s+(?:the\s+)?([^)]{2,40})\)?", re.I)


def read_loc_line(game, engine):
    """The newest 'Current location: x / y / z (Near ...)' in the system-
    message window: (x, y, z or None, place name or None), or None."""
    coords, name = read_loc_lines(game, engine)
    return (*coords[-1], name) if coords else None


def read_loc_lines(game, engine):
    """All 'Current location' readings shown in the system-message window,
    oldest first: ([(x, y, z or None), ...], newest place name or None)."""
    gx, gy, gw, gh = r.game_client_rect(game)
    lines = asyncio.run(r.ocr_lines(engine, *r.capture_region(
        gx, gy + int(gh * 0.12), int(gw * 0.3), int(gh * 0.8), 2)))
    lines = [line.replace(" ,", ",") for line in lines]
    # The OCR may read the window as two columns - all the "Current
    # location:" labels first, then all the number lines - so the number
    # lines ("x / y / z", the height sometimes on the next line) are read on
    # their own; they come top to bottom, the newest last.
    coords = []
    for i, line in enumerate(lines):
        m = COORD_RE.search(line)
        if not m:
            continue
        try:
            x, y = num(m.group(1)), num(m.group(2))
            z = num(m.group(3)) if m.group(3) else None
        except ValueError:
            continue
        if z is None and i + 1 < len(lines):  # the height wrapped onto the next line
            nz = re.match(r"\s*(-?\d[\d,]*)", lines[i + 1])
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
    # The place name: "(Near the Town of Dion)" - often split over lines/columns.
    text = " ".join(lines)
    names = re.findall(r"Near\s+(?:the\s+)?([A-Z][^()]{1,40}?)\)", text)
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

    def region(self, x, y):
        key = G.region_of(x, y)
        if key not in self.regions:
            self.regions[key] = G.Region(*key)
        return self.regions[key]

    def plan(self, start, goal, z):
        """A* on cells (8 directions) between start and goal (world x, y),
        avoiding cells near obstacles. Returns world points or None."""
        import cv2
        # World cells (world // 16) - the search area may span region borders.
        s = (int(start[0] // G.CELL), int(start[1] // G.CELL))
        g = (int(goal[0] // G.CELL), int(goal[1] // G.CELL))
        x0, y0 = min(s[0], g[0]) - SEARCH_MARGIN, min(s[1], g[1]) - SEARCH_MARGIN
        x1, y1 = max(s[0], g[0]) + SEARCH_MARGIN, max(s[1], g[1]) + SEARCH_MARGIN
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
        penalty = np.where(dist < CLEARANCE, (CLEARANCE - dist) * 3.0, 0.0)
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
        if not (0 <= lg[0] < free.shape[0] and 0 <= lg[1] < free.shape[1]) or not free[lg]:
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
            while j > i + 1 and not self._clear(free, dist, cells[i], cells[j]):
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
                if key not in self.regions:
                    if not os.path.exists(os.path.join(G.GEO_DIR, f"{rx}_{ry}.l2j")):
                        continue
                    self.regions[key] = G.Region(rx, ry)
                reg = self.regions[key]
                gx0, gy0 = (rx - G.TILE_X_OFFSET) * n, (ry - G.TILE_Y_OFFSET) * n  # region's first cell
                ax0, ay0 = max(x0, gx0), max(y0, gy0)
                ax1, ay1 = min(x1, gx0 + n), min(y1, gy0 + n)
                if ax0 >= ax1 or ay0 >= ay1:
                    continue
                found = True
                nswe[ax0 - x0:ax1 - x0, ay0 - y0:ay1 - y0] = reg.nswe[ax0 - gx0:ax1 - gx0, ay0 - gy0:ay1 - gy0]
                zz[ax0 - x0:ax1 - x0, ay0 - y0:ay1 - y0] = reg.z[ax0 - gx0:ax1 - gx0, ay0 - gy0:ay1 - gy0]
                for (cx, cy), layers in reg.layers.items():  # the layer at our height
                    wx, wy = cx + gx0, cy + gy0
                    if ax0 <= wx < ax1 and ay0 <= wy < ay1:
                        h, v = min(layers, key=lambda l: abs(l[0] - z))
                        zz[wx - x0, wy - y0], nswe[wx - x0, wy - y0] = h, v
        return (nswe, zz) if found else (None, None)

    @staticmethod
    def _clear(free, dist, a, b):
        n = int(max(abs(b[0] - a[0]), abs(b[1] - a[1]))) + 1
        for t in np.linspace(0, 1, n):
            x, y = int(round(a[0] + (b[0] - a[0]) * t)), int(round(a[1] + (b[1] - a[1]) * t))
            if not free[x, y] or (dist[x, y] < CLEARANCE and t not in (0, 1)):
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


class GeoWalker:
    """Walks one character by the geodata until told to stop.

    game: its window. stop: a threading.Event that ends the walk. busy(): True
    while it must not walk or type (a fight - Auto Hunt has a target - or the
    helper typing something); after that it reads /loc and plans again.
    esc_stops: Esc ends it (the command line); in the helper the button does.
    note(text): where to log. folder: where path pictures go (or None).
    """

    def __init__(self, game, stop, busy=lambda: False, esc_stops=False, note=print,
                 folder=None, goal=None, typing_lock=None, stops=None, loop=False):
        self.game, self.stop, self.busy = game, stop, busy
        self.esc_stops, self.note, self.folder = esc_stops, note, folder
        # Where to go: one goal, or saved spots walked in turn (loop: round
        # and round). None of them: explore.
        self.stops = [tuple(s[:2]) for s in (stops or ([goal] if goal else []))]
        self.loop = loop
        self.typing_lock = typing_lock
        self.held = set()
        self.camera = None  # map degrees the camera looks (= where W walks)
        self.geo = GeoMap()
        self.mm = M.MiniMap()
        self.engine = None
        self.reached = self.stuck = 0

    # -- input
    def key(self, k, down):
        r.send_inputs([r.key_event(VK[k], up=not down)])
        (self.held.add if down else self.held.discard)(k)

    def release_all(self):
        for k in list(self.held):
            self.key(k, False)

    def turn(self, counts):
        gx, gy, gw, gh = r.game_client_rect(self.game)
        r.move_mouse(gx + int(gw * TURN_SPOT[0]), gy + int(gh * TURN_SPOT[1]))
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTDOWN)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_MOVE, int(counts), 0)])
        time.sleep(0.04)
        r.send_inputs([r.mouse_input(r.MOUSEEVENTF_RIGHTUP)])
        if self.camera is not None:
            self.camera = (self.camera + int(counts) / PER_DEG) % 360

    def check(self):
        if self.stop.is_set():
            raise Stop("turned off")
        if self.esc_stops and user32.GetAsyncKeyState(VK_ESCAPE) & 0x8000:
            raise Stop("you pressed Esc")

    def can_act(self):
        """The game in front and nothing else going on (no fight, no typing)."""
        return user32.GetForegroundWindow() == self.game and not self.busy()

    def wait_until_free(self):
        """Hold still while there's a fight (or the game isn't in front);
        True if we had to wait (then where we are must be read again)."""
        if self.can_act():
            return False
        self.release_all()
        waited_for = "fight" if self.busy() else "the game in front"
        self.note(f"waiting for {waited_for}...")
        free_since = None
        while True:
            self.check()
            if self.can_act():
                free_since = free_since or time.monotonic()
                if time.monotonic() - free_since >= FIGHT_GRACE:
                    self.note("free again - reading where we are")
                    return True
            else:
                free_since = None
            time.sleep(0.2)

    # -- where am I
    def read_loc(self):
        """Type /loc and read the newest 'Current location' line. W is let go
        first (with the chat open, keys type letters instead of walking)."""
        if self.engine is None:
            self.engine = r.create_ocr_engine()
        was_walking = "W" in self.held
        self.release_all()
        lock = self.typing_lock
        if lock is not None and not lock.acquire(timeout=5):
            return None
        try:
            if not self.can_act():
                return None
            type_loc()
        finally:
            if lock is not None:
                lock.release()
        time.sleep(0.7)  # the new line takes a moment to show
        found = read_loc_line(self.game, self.engine)
        if was_walking and self.can_act():
            self.key("W", True)
        return found[:3] if found else None

    def camera_from_minimap(self):
        gx, gy, gw, gh = r.game_client_rect(self.game)
        w, h, b = r.capture_scaled(gx, gy, gw, gh, gw, gh)
        info = self.mm.read(Image.frombuffer("RGBA", (w, h), b, "raw", "BGRA", 0, 1).convert("RGB"))
        return info["heading"] if info and info["heading"] is not None else None

    def unstick(self):
        self.release_all()
        for k in random.sample(["A", "D"], 2) + ["S"]:
            self.check()
            if not self.can_act():
                return
            self.key(k, True)
            time.sleep(0.7)
            self.key(k, False)

    # -- the walk
    def run(self):
        try:
            self._run()
        except Stop as e:
            self.note(f"stopped: {e}")
        except Exception:
            import traceback
            self.note("ERROR:\n" + traceback.format_exc())
        finally:
            self.release_all()
            self.note(f"reached {self.reached} goals, stuck {self.stuck} times")

    def _next_stop_possible(self, i):
        """Is there a spot after spot i (round and round: always)?"""
        return self.loop or i + 1 < len(self.stops)

    def _start_here(self):
        """Read /loc until it works. Returns (x, y, z), or None if there's no
        geodata for this place."""
        for _ in range(5):
            self.check()
            self.wait_until_free()
            loc = self.read_loc()
            if loc is not None and loc[2] is not None:
                if not os.path.exists(os.path.join(G.GEO_DIR, "%d_%d.l2j" % G.region_of(*loc[:2]))):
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
        self.camera = self.camera_from_minimap() or 90.0
        visited, path, goal = [], None, None
        stop_i = 0  # which of self.stops we're heading for

        def route_to(dest):
            """Waypoints to dest: just dest when it's near, else a route over
            the geodata (l2_route) cut into waypoints. None: no way there."""
            if math.dist(pos, dest) <= ROUTE_FROM:
                return [dest]
            import l2_route
            self.note(f"planning a route to {dest[0]:.0f},{dest[1]:.0f} ({math.dist(pos, dest):.0f} units)...")
            points = l2_route.route(pos, dest, progress=None)
            if not points:
                self.note(f"no route to {dest[0]:.0f},{dest[1]:.0f} found on the geodata")
                return None
            wps = [p[:2] for p in l2_route.waypoints(points)] + [dest]
            self.note(f"route: {sum(math.dist(a[:2], b[:2]) for a, b in zip(points, points[1:])):.0f}"
                      f" units, {len(wps)} waypoints")
            if self.folder:
                try:
                    l2_route.draw(points, wps, os.path.join(self.folder, f"route_{stop_i + 1}.png"))
                except Exception:
                    pass
            return wps

        instant, arrived_t = 0, -10.0  # spots reached one right after another (no walking)
        route = []  # waypoints still ahead to the current stop (the last is the stop)
        if self.stops:
            route = route_to(self.stops[0])
            if route is None:
                return
            goal = route[0]
            if len(self.stops) > 1:
                self.note(f"walking between {len(self.stops)} spots" + (", round and round" if self.loop else ""))
        speed, steer_err, walk_since = 0.0, 0.0, None
        next_report = 0.0
        while True:
            self.check()
            # A fight (or the game not in front): hold still, then start afresh from /loc.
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
            if goal is None:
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
                path = self.geo.plan(pos, goal, z)
                if not path:
                    if route and len(route) > 1:
                        self.note(f"no path to waypoint {goal[0]:.0f},{goal[1]:.0f} - the next one")
                        route.pop(0)
                        goal = route[0]
                        continue
                    self.note(f"no path to {goal[0]:.0f},{goal[1]:.0f} - another goal")
                    if self.stops:  # this spot can't be reached: on to the next one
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
                self.note(f"path to {goal[0]:.0f},{goal[1]:.0f}: {len(path)} points,"
                          f" {sum(math.dist(a, b) for a, b in zip([pos] + path, path)):.0f} units"
                          + (f" ({len(route)} waypoints left)" if route else ""))
                if self.folder:
                    try:
                        draw_plan(self.geo, pos, z, path, goal, visited,
                                  os.path.join(self.folder, f"plan_{len(visited):03d}.png"))
                    except Exception:
                        pass  # only a picture (e.g. a path over a region border)
            if math.dist(pos, goal) < ARRIVED:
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
                    instant = instant + 1 if math.dist(pos, self.stops[stop_i]) < ARRIVED and                         time.monotonic() - arrived_t < 1.0 else 0
                    arrived_t = time.monotonic()
                    if instant >= len(self.stops):
                        self.release_all()
                        self.note(f"the spots are all within {ARRIVED} units of each other - save them"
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
            # Steer at the path point at least LOOK_AHEAD away.
            while len(path) > 1 and math.dist(pos, path[0]) < LOOK_AHEAD:
                path.pop(0)
            tx, ty = path[0]
            want = math.degrees(math.atan2(-(ty - pos[1]), tx - pos[0])) % 360  # map angle
            err = M.angle_diff(want, self.camera)
            steer_err = (1 - STEER_SMOOTH) * steer_err + STEER_SMOOTH * err
            walk = abs(steer_err) < WALK_TURN
            if walk and "W" not in self.held:
                self.key("W", True)
                walk_since = walk_since or now
            elif not walk and "W" in self.held:
                self.key("W", False)
            if abs(steer_err) > 3:
                self.turn(float(np.clip(steer_err * TURN_GAIN * PER_DEG, -TURN_MAX, TURN_MAX)))
            time.sleep(0.12)
            dt = time.monotonic() - now
            if "W" in self.held and speed > 0:  # run the position on between /locs
                a = math.radians(self.camera)
                pos[0] += math.cos(a) * speed * dt
                pos[1] -= math.sin(a) * speed * dt

            # /loc now and then: the true position, our real direction and speed.
            if time.monotonic() - last_loc_t >= LOC_EVERY and self.can_act():
                walking = "W" in self.held
                loc = self.read_loc()
                t_loc = time.monotonic()
                if loc is not None and loc[2] is None:
                    loc = (loc[0], loc[1], z)  # the height was cut off: keep the last one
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
                        travel = math.degrees(math.atan2(-(loc[1] - last_loc[1]), loc[0] - last_loc[0])) % 360
                        self.camera = (self.camera + 0.7 * M.angle_diff(travel, self.camera)) % 360
                        v = moved / max(0.5, t_loc - good_t)
                        speed = 0.6 * speed + 0.4 * v if speed else v
                    if math.dist(pos, loc[:2]) > 250:
                        path = None  # far off the estimate: plan again from the true spot
                    pos, z = [float(loc[0]), float(loc[1])], loc[2]
                    if walking and moved < 25 and walk_since and t_loc - walk_since > 2:
                        self.stuck += 1
                        self.note(f"STUCK at {loc} - trying A, D, S")
                        self.unstick()
                        path = None
                    last_loc, last_loc_t, good_t = loc, t_loc, t_loc
                    seen_locs.add(tuple(loc[:2]))
                else:
                    last_loc_t = t_loc
            if time.monotonic() >= next_report:
                next_report = time.monotonic() + 5
                self.note(f"at {pos[0]:.0f},{pos[1]:.0f}  goal {goal[0]:.0f},{goal[1]:.0f}"
                          f" ({math.dist(pos, goal):.0f} away)  camera {self.camera:.0f}  want {want:.0f}"
                          f"  speed {speed:.0f}/s  walking {'W' in self.held}")


def main():
    import threading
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
