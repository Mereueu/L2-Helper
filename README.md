# L2 Helper

A Windows overlay helper for Lineage II (PC version).

## Features

- **Overlay** in the game's own style (L2H logo, resizable, can be minimized to its title bar).
- **Target** name read from the game's target window (Windows OCR).
- **Spam**: presses chosen keys at a set speed - also in games that are in the background or
  minimized, and with its own keys per character (**SpamEdit**).
- **Invite CP / Edit CP**: types `/invite` for each saved name.
- **Retaliate**: when the attack icon appears, clicks it, holds Ctrl and spams.
- **A. Ress / A. Party**: accepts resurrections and party invitations.
- **Multibar**: live previews of every game window; click one to switch. Character names are
  read from each game's CP/HP/MP/VP status window.
- **Phone**: control the helper and watch the games from a phone (same Wi-Fi, or anywhere via a
  Cloudflare quick tunnel), with a PIN. Tap = click, hold = right button / camera turn.
- **Auto Walk**: reads `/loc`, loads the geodata of that area and explores it on planned paths
  round trees, rocks and walls (W + right-button steering, no left clicks). While the game's
  Auto Hunt fights (a target is selected) it holds still; afterwards it reads `/loc` and walks on.
- **Patrol / Spots**: up to 4 saved spots ("Save here" types `/loc` and keeps the place, named
  after the game's "Near ..." name); Patrol walks between them round and round, with routes of
  waypoints over several geodata regions for far spots, pausing for Auto Hunt fights.
- **License**: one PC per key, expiry inside the key.
- Works at any game resolution and Windows display scaling.

## Tools (`tools/`)

- `l2_recorder.py` - records a character's screen, keys and mouse (incl. mouse-look) for learning a route.
- `l2_replay.py` - replays a recorded walk.
- `l2_visual.py` - recognises where along a recorded route the character is (OpenCV point
  matching) and how far it's turned; learns from successful runs ("experiences").
- `l2_follow.py` - walks a recorded route, steered by vision.
- `l2_geodata.py` - reads L2J geodata region files (`.l2j`) and finds paths on them.
- `l2_geonav.py` - the walker behind Auto Walk / Patrol (also usable from the command line).
- `l2_route.py` - long routes over several regions (128-unit blocks, slope-aware), cut into waypoints.
- `l2_place.py`, `l2_pathview.py` - DINOv2 place recognition and walkable-ground detection.
- `l2_minimap.py`, `l2_explore.py`, `l2_mapview.py` - minimap reading and minimap-steered exploring.
- `l2_roam.py` - roaming open land with DINOv2 collision avoidance.

## Running from source

Windows, Python 3.14, run as administrator (the game runs as admin).

```
py -3.14 -m pip install winrt-runtime winrt-Windows.Media.Ocr winrt-Windows.Globalization winrt-Windows.Graphics.Imaging winrt-Windows.Storage.Streams winrt-Windows.Foundation
py -3.14 random_clicker.py
```

The tools (and Auto Walk / Patrol) also need `numpy`, `opencv-python-headless` and `Pillow`;
the DINOv2 tools also `torch`, `torchvision` and `transformers`.

## Geodata (not in the repository)

Auto Walk and Patrol need L2J geodata in a `geodata\` folder next to the program: the region
files `XX_YY.l2j` from [Zyno/L2J_Geodata_Hi5](https://github.com/Zyno/L2J_Geodata_Hi5)
(High Five, GPL-3.0, ~950 MB). Areas that didn't exist in High Five (e.g. Replica / Mountain of
the Gods) have no geodata, so Auto Walk can't walk there.
Internet access for the phone needs `cloudflared.exe` (Cloudflare's official release) next to
the program or in `tools\cloudflared\`.

## License secret (not in the repository)

License keys are checked with a secret that is **not** in this repository. Put it in
`license_secret.txt` (64 hex digits) next to `random_clicker.py`. `build_exe.ps1` builds it into
`L2 Helper.exe`. Keep it private: anyone with it can make license keys.

## Building the .exe

```
py -3.14 -m pip install pyinstaller
.\build_exe.ps1
```
