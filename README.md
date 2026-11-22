# L2 Helper

A Windows overlay helper for Lineage II (PC version).

## Features

- **Overlay**: a flat dark panel of icon tiles (a tile is outlined in gold while its feature is
  on), docked to the left edge of the screen. The chevron on its side slides it away into the
  edge, leaving a small tab, and back. Resizable, and it folds to its title bar.
- **Character names** are read straight from each client's memory (read-only), so every game
  shows its character's name without switching to it - on the MultiView tiles, in the Spam and
  Dualplay lists, in the Radar and on the phone.
- **Target**: the selected target's name (player or NPC), read from game memory (read-only).
- **Spam**: presses chosen keys at a set speed - also in games that are in the background or
  minimized, and with its own keys per character. The **Spam** button opens the window, which
  has a Start/Stop toggle at the top and the per-character keys below it.
- **Dualplay**: keys pressed in the main game (the one Dualplay was turned on in) are pressed
  once in the characters ticked in the Dualplay window, also in the background or minimized. Only
  the listed keys are copied (not clicks, and not while Shift, Ctrl, Alt or the Windows key is
  held), so each character does what that key means on its own hotbar. Each character can skip
  keys (Z on a healer). With a healer and its resurrect key chosen, whoever dies (position N in
  the main game's party window = name N of the CP list, or the name read there) is resurrected
  from the background: the healer gets `/target Name`, then that key. One window holds the
  Start/Stop toggle and the per-character list.
- **CP**: one button to edit the saved name list and type `/invite` for each name on it.
- **Actions**: one button opens four independent on/off toggles:
  - **Retaliate**: when the attack icon appears, clicks it, holds Ctrl and spams.
  - **A. Ress / A. Party**: accept resurrections and party invitations. After accepting a
    resurrection, A. Ress waits 2 seconds and presses Z (Auto Hunt) once. A. Ress also watches
    the games behind other windows and accepts there without switching to them (not minimized
    ones: they have no picture to read).
  - **P. Ress**: when one of your characters in the party dies (HP bar empty in the party window,
    or the status window of the game in front) and the healer is alive: Spam off, switch to the
    healer, click the dead character's name in the party window, click the resurrection skill
    (found by its icon - Blessed Resurrection, built in), switch to the dead character, press OK
    on the offer, press Z (Auto Hunt), Spam on again. The healer is Thyme unless
    `party_ress.json` next to the program says `{"healer": "Name"}`.
- **MultiView**: live previews of every game window, docked to the right edge of the screen;
  click one to switch. Each tile is labelled with its character's name (from memory). Its
  chevron slides it away into the edge and back, like the main panel.
- **Radar**: warns when a watched player is near. Add a player by targeting them or by typing
  their name while they're in sight (the name is matched from memory). While it's open it also
  lists the nearby players and monsters by name, with distances, from a periodic read-only
  memory scan.
- **Phone**: control the helper and watch the games from a phone (same Wi-Fi, or anywhere via a
  Cloudflare quick tunnel), with a PIN. Tap = click, hold = right button / camera turn. The
  phone page can also edit the Spam settings and the CP names, and shows every game live
  (MultiView). The ⌨ button on the game screen opens an on-screen keyboard (F1-F12, numbers,
  letters, Esc / Tab / Enter / arrows, one-shot Shift / Ctrl / Alt) whose keys are pressed in
  the game being streamed, plus a chat line that is typed into the game's chat.
- **Auto Walk**: reads `/loc`, loads the geodata of that area and explores it on planned paths
  round trees, rocks and walls (W + right-button steering, no left clicks). While the game's
  Auto Hunt fights (a target is selected) it holds still; afterwards it reads `/loc` and walks on.
  It reads which way the camera looks from the minimap's view cone at every step. When `/loc` doesn't
  change while it walks, it has bumped into something the geodata lacks: it marks that spot as an
  obstacle (`learned_obstacles.json`, used by later walks),
  steps back and goes round it.
  Safety: the character dead or a player attacking (the pink attack icon) - it stops.
- **Patrol / Routes**: up to 4 saved spots ("Save here" types `/loc` and keeps the place, named
  after the game's "Near ..." name); Patrol walks between them round and round, with routes of
  waypoints over several geodata regions for far spots, pausing for Auto Hunt fights. The Routes
  window holds both the saved Spots and the generated Paths.
- **Zone**: roam only within a radius of where you stand, so Auto Hunt keeps to one area. The window
  shows a live top-down map (zone circle, your character, nearby monsters, from memory - no minimap),
  a radius you can adjust, and "Add target" to go only for certain monster types. Dragged more than
  200 units past the edge (a fight pulled you out), it turns Auto Hunt off (Z), drops the target
  (Esc) and walks back in, then turns Auto Hunt on again.
- **AI Hunt**: a local LLM (Ollama **gemma3**) decides *where* to hunt. Open the **Hunt Zone** window,
  set a radius and press **AI Hunt (gemma3)**: every ~30 s the model looks at how many monsters are
  around you and your saved **Spots**, and either keeps hunting where you are or sends the character to
  one of your spots when an area empties out - the geodata walker travels there and Auto Hunt fights, as
  in Hunt Zone. It never rests (HP/MP is left to the game). Needs Ollama running with `gemma3:12b` and a
  couple of saved Spots to move between; if the model is unreachable it just keeps hunting in place.
- **Follow**: the same hunt, but the zone tracks another character you pick instead of standing
  still - so your character keeps killing near them wherever they go. Pick a nearby character from
  the list (names read from memory), set a radius, Start; the zone centre slides onto their live
  position. When they move beyond the hunt circle, your character paths to them over the geodata
  (round walls, not into them), re-planning as they walk, while Auto Hunt keeps killing on the way.
  The map centres on them (gold diamond) with your character shown too. If they move out
  of range it holds the last spot until they come back.
- **AI**: a learning agent that watches you play, then plays by itself and improves from its own
  results. The **AI** tile opens its steps in order: Calibrate bars (mark HP / MP / CP / EXP /
  target HP once), Record me, Train, Play, Improve, and Auto (Play + Improve, repeated), with Stop
  and the agent's latest line underneath. The tile stays lit while a step is running. In the
  game, Scroll Lock stops Record / Play and Pause pauses them. The agent is a separate program,
  `L2AgentApp` (PyTorch, ~4 GB, not packed into this .exe - like L2 Trainer): put its folder next
  to `L2 Helper.exe`, or its path in `ai_agent.json` (`{"path": "...\\L2AgentApp.exe"}`). It works
  from the screen and the keyboard/mouse only, on the game that was last in front.
- **License**: one PC per key, expiry inside the key.
- Works at any game resolution and Windows display scaling.

## Tools (`tools/`)

- `l2_reader.py` - reads character position, target and character names from the game's memory
  (read-only: query + read access only, no writing or injection).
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

Windows OCR is still used to read the accept dialogs (A. Ress) and to scan on-screen names; the
character names and the target id come from game memory. The tools (and Auto Walk / Patrol) also
need `numpy`, `opencv-python-headless` and `Pillow`; the DINOv2 tools also `torch`, `torchvision`
and `transformers`.

## Geodata (not in the repository)

Auto Walk and Patrol need L2J geodata in a `geodata\` folder next to the program: the region
files `XX_YY.l2j`. A prebuilt set is attached to the
[`geodata` release](https://github.com/Mereueu/L2-Helper/releases/tag/geodata) - download
`geodata.zip` and extract it so `geodata\` sits beside `L2 Helper.exe`. To build your own from
the current game client, use l2mapconv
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
