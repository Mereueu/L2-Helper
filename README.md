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
- **License**: one PC per key, expiry inside the key.
- Works at any game resolution and Windows display scaling.

## Tools (`tools/`)

- `l2_recorder.py` - records a character's screen, keys and mouse (incl. mouse-look) for learning a route.
- `l2_replay.py` - replays a recorded walk.
- `l2_visual.py` - recognises where along a recorded route the character is (OpenCV point
  matching) and how far it's turned; learns from successful runs ("experiences").
- `l2_follow.py` - walks a recorded route, steered by vision.

## Running from source

Windows, Python 3.14, run as administrator (the game runs as admin).

```
py -3.14 -m pip install winrt-runtime winrt-Windows.Media.Ocr winrt-Windows.Globalization winrt-Windows.Graphics.Imaging winrt-Windows.Storage.Streams winrt-Windows.Foundation
py -3.14 random_clicker.py
```

The tools also need `numpy`, `opencv-python-headless` and `Pillow`.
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
