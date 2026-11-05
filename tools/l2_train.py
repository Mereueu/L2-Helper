"""L2 Trainer.exe: label the recorded walks not labelled yet (or recorded on
since), then train l2_seeing's model on them all (seeing_model.pt).

Apart from L2 Helper.exe: PyTorch is over 4 GB, and the helper would unpack it
at every start. Looks for Capture\\drive\\, geodata\\ and
learned_obstacles.json next to the program.
"""
import io
import json
import os
import sys
import traceback

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l2_geodata as G  # noqa: E402
import l2_seeing as S  # noqa: E402

REGIONS_KEEP = 9  # geodata regions kept loaded (the 9 used last)


class Geo:
    """What labelling needs of l2_geonav.GeoMap (which brings the whole helper along)."""

    def __init__(self):
        self.regions = {}
        self.learned = {}
        try:
            with open(os.path.join(S.ROOT, "learned_obstacles.json"), encoding="utf-8") as f:
                self.learned = {(int(x), int(y)): int(z) for x, y, z in json.load(f)}
        except (OSError, ValueError, TypeError):
            pass

    def region(self, x, y):
        key = G.region_of(x, y)
        reg = self.regions.pop(key, None) or G.Region(*key)
        self.regions[key] = reg  # (the newest last)
        if len(self.regions) > REGIONS_KEEP:
            del self.regions[next(iter(self.regions))]
        return reg


def to_label():
    """The walks with no labels yet, or recorded on since they were labelled."""
    found = []
    for name in sorted(os.listdir(S.DRIVE_DIR)):
        log, labels = (os.path.join(S.DRIVE_DIR, name, f) for f in ("log.jsonl", "labels.jsonl"))
        if os.path.exists(log) and (not os.path.exists(labels) or os.path.getmtime(log) > os.path.getmtime(labels)):
            found.append(os.path.dirname(log))
    return found


def main():
    if not os.path.isdir(S.DRIVE_DIR):
        print(f"no recorded walks: {S.DRIVE_DIR} doesn't exist")
        return
    folders = to_label()
    if folders:
        print(f"labelling {len(folders)} walks...", flush=True)
        geo = Geo()
        for fo in folders:
            n, total = S.label(fo, geo)
            print(f"{os.path.basename(fo)}: {n} of {total} pictures labelled", flush=True)
    print("training...", flush=True)
    S.train(log=lambda text: print(text, flush=True))


def serve():
    """The walker's camera (l2_seeing.ModelSight), --serve: prints READY, then
    for each picture read from its input (4 bytes length, JPEG) a line with
    the free distance along each of RAYS. Ends when its input does."""
    from PIL import Image
    answers, sys.stdout = sys.stdout, sys.stderr  # (only these lines: libraries print too)
    model = S.FreeSpace()
    print("READY", file=answers, flush=True)
    pictures = sys.stdin.buffer
    while True:
        size = pictures.read(4)
        if len(size) < 4:
            return
        free = model.predict(Image.open(io.BytesIO(pictures.read(int.from_bytes(size, "little")))))
        print(json.dumps([round(free[ray]) for ray in S.RAYS]), file=answers, flush=True)


if __name__ == "__main__":
    if "--serve" in sys.argv:
        serve()
        sys.exit()
    try:
        main()
    except Exception:
        traceback.print_exc()
    if sys.stdin is not None and sys.stdin.isatty():
        input("Press Enter to close.")
