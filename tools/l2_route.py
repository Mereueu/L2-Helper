"""Long routes across several geodata regions (e.g. from Heine to Giran).

The world is looked at in blocks (128 x 128 world units, 8 x 8 cells): a
block is passable when most of its cells are open all round, and you can step
to a neighbouring block when their ground heights are close. A* on that
coarse grid gives the route; it's then cut into waypoints a walker can plan
finely between (l2_geonav).

    py -3.14 l2_route.py x1,y1 x2,y2      (prints the waypoints, draws the route)
"""
import heapq
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_geodata as G  # noqa: E402

BLOCK = G.CELL * G.BLOCK_CELLS  # 128 world units
OPEN_SHARE = 0.7  # this share of a block's cells open all round: passable
MAX_BLOCK_STEP = 160  # ground height change to a neighbouring block you can still walk
CLIMB_COST = 3  # extra cost per unit of climb per unit of distance (any slope)
STEEP_COST = 20  # and much more for slopes steeper than ~22 degrees
WAYPOINT_EVERY = 1500  # world units between waypoints
MARGIN_REGIONS = 1  # extra regions round start and goal the route may use


def block_grid(rx, ry, folder=G.GEO_DIR):
    """(passable 256x256, ground height 256x256) of one region's blocks, or
    None if there's no geodata for it."""
    if not os.path.exists(os.path.join(folder, f"{rx}_{ry}.l2j")):
        return None
    reg = G.Region(rx, ry, folder)
    n = G.REGION_BLOCKS
    nswe = reg.nswe.reshape(n, 8, n, 8).transpose(0, 2, 1, 3).reshape(n, n, 64)
    z = reg.z.reshape(n, 8, n, 8).transpose(0, 2, 1, 3).reshape(n, n, 64).astype(np.float32)
    open_ = nswe == 15
    share = open_.mean(axis=2)
    zs = np.where(open_, z, np.nan)
    with np.errstate(all="ignore"):
        ground = np.nanmedian(zs, axis=2)
        spread = np.nanmax(zs, axis=2) - np.nanmin(zs, axis=2)
    passable = (share >= OPEN_SHARE) & (spread <= 2 * MAX_BLOCK_STEP)
    return passable, np.nan_to_num(ground, nan=0.0)


def route(start, goal, folder=G.GEO_DIR, progress=None):
    """World points (block centres) from start to goal (world x, y), or None."""
    rs, rg = G.region_of(*start), G.region_of(*goal)
    rx0 = min(rs[0], rg[0]) - MARGIN_REGIONS
    ry0 = min(rs[1], rg[1]) - MARGIN_REGIONS
    rx1 = max(rs[0], rg[0]) + MARGIN_REGIONS
    ry1 = max(rs[1], rg[1]) + MARGIN_REGIONS
    n = G.REGION_BLOCKS
    w, h = (rx1 - rx0 + 1) * n, (ry1 - ry0 + 1) * n
    passable = np.zeros((w, h), bool)
    ground = np.zeros((w, h), np.float32)
    for rx in range(rx0, rx1 + 1):
        for ry in range(ry0, ry1 + 1):
            grid = block_grid(rx, ry, folder)
            if progress:
                progress(f"region {rx}_{ry}: {'read' if grid else 'no geodata'}")
            if grid is None:
                continue
            p, g = grid
            passable[(rx - rx0) * n:(rx - rx0 + 1) * n, (ry - ry0) * n:(ry - ry0 + 1) * n] = p
            ground[(rx - rx0) * n:(rx - rx0 + 1) * n, (ry - ry0) * n:(ry - ry0 + 1) * n] = g
    x0w = (rx0 - G.TILE_X_OFFSET) * G.REGION_SIZE
    y0w = (ry0 - G.TILE_Y_OFFSET) * G.REGION_SIZE

    def to_block(p):
        return int((p[0] - x0w) // BLOCK), int((p[1] - y0w) // BLOCK)

    def nearest_passable(b, r=12):
        best = None
        for dx in range(-r, r + 1):
            for dy in range(-r, r + 1):
                x, y = b[0] + dx, b[1] + dy
                if 0 <= x < w and 0 <= y < h and passable[x, y]:
                    d = dx * dx + dy * dy
                    if best is None or d < best[0]:
                        best = (d, (x, y))
        return best[1] if best else None

    s, g = nearest_passable(to_block(start)), nearest_passable(to_block(goal))
    if s is None or g is None:
        return None
    # Towns behind walls: their gates are narrower than a block, so the goal
    # may be cut off at this coarse level. Then aim at the reachable block
    # nearest to it (outside the gate); the walker plans the last stretch finely.
    from collections import deque
    seen = np.zeros((w, h), bool)
    seen[s] = True
    queue = deque([s])
    while queue:
        c = queue.popleft()
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            x, y = c[0] + dx, c[1] + dy
            if 0 <= x < w and 0 <= y < h and passable[x, y] and not seen[x, y] \
                    and abs(ground[x, y] - ground[c]) <= MAX_BLOCK_STEP:
                seen[x, y] = True
                queue.append((x, y))
    if not seen[g]:
        xs, ys = np.nonzero(seen)
        i = int(np.argmin((xs - g[0]) ** 2 + (ys - g[1]) ** 2))
        if progress:
            progress(f"the goal is cut off at block level - heading for the nearest reachable"
                     f" spot, {math.hypot(xs[i] - g[0], ys[i] - g[1]) * BLOCK:.0f} units from it")
        g = (int(xs[i]), int(ys[i]))
    # Keep away from block edges of the passable area (cliffs, walls, water edges).
    import cv2
    dist = cv2.distanceTransform(passable.astype(np.uint8), cv2.DIST_L2, 3)
    penalty = np.where(dist < 3, (3 - dist) * 1.5, 0.0)
    moves = [(1, 0, 1.0), (-1, 0, 1.0), (0, 1, 1.0), (0, -1, 1.0),
             (1, 1, 1.414), (1, -1, 1.414), (-1, 1, 1.414), (-1, -1, 1.414)]
    best = {s: 0.0}
    came = {}
    heap = [(0.0, 0.0, s)]
    while heap:
        _, cost, c = heapq.heappop(heap)
        if c == g:
            break
        if cost > best.get(c, 1e18):
            continue
        for dx, dy, step in moves:
            nx, ny = c[0] + dx, c[1] + dy
            if not (0 <= nx < w and 0 <= ny < h) or not passable[nx, ny]:
                continue
            if abs(ground[nx, ny] - ground[c]) > MAX_BLOCK_STEP * step:
                continue
            if dx and dy and not (passable[c[0] + dx, c[1]] and passable[c[0], c[1] + dy]):
                continue
            # Climbing or descending costs extra: valleys and level ground first.
            climb = abs(float(ground[nx, ny]) - float(ground[c])) / BLOCK
            nc = cost + step + penalty[nx, ny] + CLIMB_COST * climb + STEEP_COST * max(0.0, climb - 0.4) ** 2
            if nc < best.get((nx, ny), 1e18):
                best[(nx, ny)] = nc
                came[(nx, ny)] = c
                heapq.heappush(heap, (nc + math.hypot(nx - g[0], ny - g[1]), nc, (nx, ny)))
    if g not in came and g != s:
        return None
    blocks, c = [g], g
    while c != s:
        c = came[c]
        blocks.append(c)
    blocks.reverse()
    return [(x0w + (bx + 0.5) * BLOCK, y0w + (by + 0.5) * BLOCK, float(ground[bx, by]))
            for bx, by in blocks]


def waypoints(points, every=WAYPOINT_EVERY):
    """Every `every` world units along the route, and its end."""
    out, run = [], 0.0
    for a, b in zip(points, points[1:]):
        run += math.dist(a[:2], b[:2])
        if run >= every:
            out.append(b)
            run = 0.0
    if not out or out[-1] != points[-1]:
        out.append(points[-1])
    return out


def draw(points, wps, out, scale_blocks=2):
    """The route over the passable blocks, north up."""
    from PIL import Image, ImageDraw
    xs, ys = [p[0] for p in points], [p[1] for p in points]
    x0, y0 = min(xs) - 4000, min(ys) - 4000
    x1, y1 = max(xs) + 4000, max(ys) + 4000
    W, H = int((x1 - x0) / (BLOCK * scale_blocks)), int((y1 - y0) / (BLOCK * scale_blocks))
    im = Image.new("RGB", (W, H), (25, 25, 30))
    # passable ground, region by region
    for rx in range(G.region_of(x0, y0)[0], G.region_of(x1, y1)[0] + 1):
        for ry in range(G.region_of(x0, y0)[1], G.region_of(x1, y1)[1] + 1):
            grid = block_grid(rx, ry)
            if grid is None:
                continue
            p, g = grid
            rgb = np.zeros((G.REGION_BLOCKS, G.REGION_BLOCKS, 3), np.uint8)
            rgb[p] = (70, 110, 70)
            tile = Image.fromarray(rgb.transpose(1, 0, 2))
            size = G.REGION_BLOCKS // scale_blocks
            tile = tile.resize((size, size), Image.NEAREST)
            ox = int(((rx - G.TILE_X_OFFSET) * G.REGION_SIZE - x0) / (BLOCK * scale_blocks))
            oy = int(((ry - G.TILE_Y_OFFSET) * G.REGION_SIZE - y0) / (BLOCK * scale_blocks))
            im.paste(tile, (ox, oy))
    d = ImageDraw.Draw(im)

    def px(p):
        return ((p[0] - x0) / (BLOCK * scale_blocks), (p[1] - y0) / (BLOCK * scale_blocks))
    d.line([px(p) for p in points], fill=(255, 220, 60), width=2)
    for p in wps:
        x, y = px(p)
        d.ellipse([x - 2, y - 2, x + 2, y + 2], fill=(255, 80, 60))
    for p, c in ((points[0], (80, 200, 255)), (points[-1], (255, 255, 255))):
        x, y = px(p)
        d.ellipse([x - 5, y - 5, x + 5, y + 5], outline=c, width=2)
    im.save(out)


if __name__ == "__main__":
    import time
    a = tuple(float(v) for v in sys.argv[1].split(","))
    b = tuple(float(v) for v in sys.argv[2].split(","))
    t = time.time()
    pts = route(a, b, progress=print)
    if not pts:
        print("no route found")
        sys.exit(1)
    length = sum(math.dist(p[:2], q[:2]) for p, q in zip(pts, pts[1:]))
    wps = waypoints(pts)
    print(f"route: {length:.0f} units, {len(wps)} waypoints, found in {time.time() - t:.0f} s")
    out = sys.argv[3] if len(sys.argv) > 3 else os.path.join(G.GEO_DIR, "route.png")
    draw(pts, wps, out)
    print("drawn:", out)
