# L2 Helper

A Windows overlay helper for Lineage II (PC version).

## Features

- **Overlay** in the game's own style (L2H logo, resizable, can be minimized to its title bar).
- **Target** name read from the game's target window (Windows OCR).
- **Spam**: presses chosen keys at a set speed - also in games that are in the background or
  minimized, and with its own keys per character (**SpamEdit**).
- **Mirror / MirrorEdit**: keys pressed in the main game (the one Mirror was turned on in) are
  pressed once in the characters ticked in MirrorEdit, also in the background or minimized. Only
  the listed keys are copied (not clicks, and not while Shift, Ctrl, Alt or the Windows key is
  held), so each character does what that key means on its own hotbar. Each character can skip
  keys (Z on a healer). With a healer and its resurrect key chosen in MirrorEdit, whoever dies
  (position N in the main game's party window = name N of the CP list, or the name read there)
  is resurrected from the background: the healer gets `/target Name`, then that key.
- **Invite CP / Edit CP**: types `/invite` for each saved name.
- **Retaliate**: when the attack icon appears, clicks it, holds Ctrl and spams.
- **A. Ress / A. Party**: accepts resurrections and party invitations. After accepting a
  resurrection, A. Ress waits 2 seconds and presses Z (Auto Hunt) once. A. Ress also watches the
  games behind other windows and accepts there without switching to them (not minimized ones:
  they have no picture to read).
- **P. Ress**: when one of your characters in the party dies (HP bar empty in the party
  window, or the status window of the game in front) and the healer is alive: Spam off, switch
  to the healer, click the dead character's name in the party window, click the resurrection
  skill (found by its icon - Blessed Resurrection, built in), switch to the dead character,
  press OK on the offer, press Z (Auto Hunt), Spam on again. The healer is Thyme unless
  `party_ress.json` next to the program says `{"healer": "Name"}`.
- **Multibar**: live previews of every game window; click one to switch. Character names are
  read from each game's CP/HP/MP/VP status window.
- **Phone**: control the helper and watch the games from a phone (same Wi-Fi, or anywhere via a
  Cloudflare quick tunnel), with a PIN. Tap = click, hold = right button / camera turn. The
  phone page can also edit the Spam settings and the CP names (like Edit CP).
- **Auto Walk**: reads `/loc`, loads the geodata of that area and explores it on planned paths
  round trees, rocks and walls (W + right-button steering, no left clicks). While the game's
  Auto Hunt fights (a target is selected) it holds still; afterwards it reads `/loc` and walks on.
  It reads which way the camera looks from the minimap's view cone at every step. When `/loc` doesn't
  change while it walks, it has bumped into something the geodata lacks: it marks that spot as an
  obstacle (`learned_obstacles.json`, used by later walks),
  steps back and goes round it.
  Safety: HP under 40% (no fight) - it sits (`/sit`) until 90%, then stands and walks on; the
  character dead or a player attacking (the pink attack icon) - it stops.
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
files `XX_YY.l2j`, built from the current game client with l2mapconv
(`l2mapconv.exe --build --client-root "<Lineage II folder>" -- XX_YY`), so newer areas like
Replica / Mountain of the Gods are covered too.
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

`.\build_exe.ps1 -Trainer` builds `L2 Trainer.exe` and its `L2 Trainer files` folder (~5 GB, keep
them together, next to `L2 Helper.exe`). Double-click it to label the new recorded walks and train
the walking model; the first run on a PC downloads DINOv2 (needs internet).
