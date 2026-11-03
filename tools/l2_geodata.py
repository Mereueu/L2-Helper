"""Read L2J geodata (.l2j region files) and find walking paths on it.

The world is cut into regions of 32768 x 32768 world units (file XX_YY.l2j);
a region is 256 x 256 blocks, a block 8 x 8 cells, a cell 16 x 16 units.
Each cell has a height (z) and four bits saying in which directions you can
step out of it (north, south, east, west). Blocks are FLAT (one height, open
everywhere), COMPLEX (one layer per cell) or MULTILAYER (several heights per
cell: bridges, caves, floors of a building).

World X grows to the east, world Y to the south (as /loc shows them).
"""
import heapq
import os
import sys

import numpy as np

CELL = 16
BLOCK_CELLS = 8
REGION_BLOCKS = 256
REGION_CELLS = REGION_BLOCKS * BLOCK_CELLS  # 2048
REGION_SIZE = REGION_CELLS * CELL  # 32768
TILE_X_OFFSET, TILE_Y_OFFSET = 20, 18  # world (0, 0) is in region 20_18
EAST, WEST, SOUTH, NORTH = 1, 2, 4, 8
MAX_STEP = 48  # z change between neighbouring cells you can still walk (world units)
GOAL_Z_NEAR = 150  # a goal's floor: within this of the height asked for (/loc's z is a bit off the ground)

# The geodata\ folder next to the program (the .exe when packed, else next to tools\).
GEO_DIR = os.path.join(os.path.dirname(os.path.abspath(sys.executable)) if getattr(sys, "frozen", False)
                       else os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "geodata")


def region_of(x, y):
    """Region file (rx, ry) holding world point x, y."""
    return (int(x) // REGION_SIZE + TILE_X_OFFSET, int(y) // REGION_SIZE + TILE_Y_OFFSET)


class Region:
    def __init__(self, rx, ry, folder=GEO_DIR):
        self.rx, self.ry = rx, ry
        self.x0 = (rx - TILE_X_OFFSET) * REGION_SIZE  # world x of the region's west edge
        self.y0 = (ry - TILE_Y_OFFSET) * REGION_SIZE  # world y of its north edge
        data = open(os.path.join(folder, f"{rx}_{ry}.l2j"), "rb").read()
        n = REGION_CELLS
        self.z = np.zeros((n, n), np.int16)  # [cx, cy]: the top layer's height
        self.nswe = np.zeros((n, n), np.uint8)
        self.layers = {}  # (cx, cy) -> [(z, nswe), ...] for multilayer cells
        self.kinds = np.zeros((REGION_BLOCKS, REGION_BLOCKS), np.uint8)
        p = 0
        for bx in range(REGION_BLOCKS):
            for by in range(REGION_BLOCKS):
                kind = data[p]
                p += 1
                self.kinds[bx, by] = kind
                cx0, cy0 = bx * BLOCK_CELLS, by * BLOCK_CELLS
                if kind == 0:  # flat: one height, open all round
                    h = int.from_bytes(data[p:p + 2], "little", signed=True)
                    p += 2
                    self.z[cx0:cx0 + 8, cy0:cy0 + 8] = h
                    self.nswe[cx0:cx0 + 8, cy0:cy0 + 8] = 15
                elif kind == 1:  # complex: 64 cells, one layer each
                    v = np.frombuffer(data, "<i2", 64, p).reshape(8, 8)
                    p += 128
                    self.z[cx0:cx0 + 8, cy0:cy0 + 8] = (v & -16) >> 1
                    self.nswe[cx0:cx0 + 8, cy0:cy0 + 8] = v & 15
                elif kind == 2:  # multilayer: per cell a count, then its layers
                    for i in range(64):
                        count = data[p]
                        p += 1
                        v = np.frombuffer(data, "<i2", count, p)
                        p += 2 * count
                        cell = (cx0 + i // 8, cy0 + i % 8)
                        layers = [(int((x & -16) >> 1), int(x & 15)) for x in v]
                        top = max(layers)
                        self.z[cell], self.nswe[cell] = top
                        if count > 1:
                            self.layers[cell] = layers
                else:
                    raise ValueError(f"unknown block type {kind} at byte {p - 1}")
        if p != len(data):
            raise ValueError(f"read {p} of {len(data)} bytes - not an L2J geodata file?")

    # -- coordinates
    def cell_of(self, x, y):
        return int((x - self.x0) // CELL), int((y - self.y0) // CELL)

    def world_of(self, cx, cy):
        return self.x0 + cx * CELL + CELL // 2, self.y0 + cy * CELL + CELL // 2

    def layer_at(self, cx, cy, z):
        """(height, nswe) of the cell's layer nearest to height z."""
        if (cx, cy) in self.layers:
            return min(self.layers[(cx, cy)], key=lambda l: abs(l[0] - z))
        return int(self.z[cx, cy]), int(self.nswe[cx, cy])

    # -- paths
    def path(self, start, goal, z, max_nodes=400000, goal_z=None):
        """A* from world point start (x, y) to goal (x, y), walking at height
        about z (and arriving at about goal_z, if given: of floors stacked
        there, that one). Returns a list of world points (x, y, z) or None."""
        s, g = self.cell_of(*start), self.cell_of(*goal)
        n = REGION_CELLS
        moves = [(1, 0, EAST, WEST), (-1, 0, WEST, EAST), (0, 1, SOUTH, NORTH), (0, -1, NORTH, SOUTH)]
        sz, _ = self.layer_at(*s, z)
        best = {(s, sz): 0.0}
        came = {}
        heap = [(0.0, 0.0, s, sz)]
        seen = 0
        while heap:
            _, cost, c, cz = heapq.heappop(heap)
            if c == g and (goal_z is None or abs(cz - goal_z) <= GOAL_Z_NEAR):
                out, key = [], (c, cz)
                while key in came or key == (s, sz):
                    out.append((*self.world_of(*key[0]), key[1]))
                    if key == (s, sz):
                        break
                    key = came[key]
                return out[::-1]
            seen += 1
            if seen > max_nodes:
                return None
            _, here = self.layer_at(*c, cz)
            for dx, dy, out_bit, in_bit in moves:
                nx, ny = c[0] + dx, c[1] + dy
                if not (0 <= nx < n and 0 <= ny < n) or not here & out_bit:
                    continue
                nz, there = self.layer_at(nx, ny, cz)
                if not there & in_bit or abs(nz - cz) > MAX_STEP:
                    continue
                key = ((nx, ny), nz)
                nc = cost + 1.0
                if nc < best.get(key, 1e18):
                    best[key] = nc
                    came[key] = (c, cz)
                    h = abs(nx - g[0]) + abs(ny - g[1])
                    heapq.heappush(heap, (nc + h, nc, (nx, ny), nz))
        return None

    def picture(self, scale=4):
        """A map of the region (north up): grey = height, red = walls
        (directions you can't step), 1 pixel per `scale` cells."""
        from PIL import Image
        z = self.z.T.astype(np.float32)  # rows = y (north at the top)
        lo, hi = np.percentile(z, 1), np.percentile(z, 99)
        g = np.clip((z - lo) / max(1, hi - lo), 0, 1) * 200 + 30
        rgb = np.stack([g, g, g], axis=2)
        wall = self.nswe.T != 15
        rgb[wall] = [220, 40, 40]
        im = Image.fromarray(rgb.astype(np.uint8))
        return im.resize((REGION_CELLS // scale, REGION_CELLS // scale), Image.BOX)


if __name__ == "__main__":
    import sys
    import time
    for name in sys.argv[1:]:
        rx, ry = (int(v) for v in os.path.basename(name).split(".")[0].split("_"))
        t = time.time()
        reg = Region(rx, ry, os.path.dirname(name) or GEO_DIR)
        kinds = np.bincount(reg.kinds.ravel(), minlength=3)
        print(f"{rx}_{ry}: read in {time.time() - t:.1f} s; blocks flat {kinds[0]}, complex {kinds[1]},"
              f" multilayer {kinds[2]}; heights {reg.z.min()}..{reg.z.max()};"
              f" world x {reg.x0}..{reg.x0 + REGION_SIZE}, y {reg.y0}..{reg.y0 + REGION_SIZE}")
        reg.picture().save(os.path.join(os.path.dirname(name) or GEO_DIR, f"{rx}_{ry}.png"))
