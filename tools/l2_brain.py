"""gemma3 strategy brain for the helper (client side, retail servers).

The helper's geodata walker and the game's Auto Hunt do the moving and fighting;
this only makes the slow, high-level call every so often: given where the
character is and what's around, decide WHERE to hunt - keep hunting here, or
walk to one of your saved spots. (It never rests; the game's own logic handles
HP/MP.)

It talks to the local Ollama model (gemma3 by default) over HTTP, so nothing
leaves the machine. Every failure path returns a safe default (keep hunting),
so a slow or missing model never stalls or misdirects the character.
"""
import json
import os
import shutil
import subprocess
import time
import urllib.request

OLLAMA_URL = "http://127.0.0.1:11434/api/chat"
MODEL = "gemma3:12b"
TIMEOUT_SECONDS = 8

ACTIONS = ("HUNT_HERE", "GO_SPOT")

_SYSTEM = (
    "You are the strategy brain for a Lineage 2 character that hunts monsters for XP. "
    "You are given the character's situation as JSON and must choose its SINGLE next high-level "
    "action. Apply these rules IN ORDER and stop at the first that matches:\n"
    "1. If nearby_monsters is 0 or 1 AND the spots list is not empty -> GO_SPOT, and pick the best "
    "spot from the list to hunt at (prefer one different from current_spot).\n"
    "2. Otherwise -> HUNT_HERE.\n"
    "Never tell it to rest or recover; it only ever hunts here or moves to a spot.\n"
    'Reply with ONLY compact JSON: {"action":"HUNT_HERE|GO_SPOT","spot":"<exact saved spot '
    'name or empty>","reason":"<max 10 words>"}. The spot MUST be copied verbatim from the '
    "provided list, and only when action is GO_SPOT; otherwise use an empty string."
)


def decide_hunt(state, model=MODEL, url=OLLAMA_URL, timeout=TIMEOUT_SECONDS):
    """state: dict with keys place, hp_pct, mp_pct, nearby_monsters, current_spot, spots(list).
    Returns (action, spot, reason). On anything unexpected returns ('HUNT_HERE', '', reason):
    keeping the character hunting is always the safe default."""
    spots = [str(s) for s in (state.get("spots") or [])]
    try:
        body = json.dumps({
            "model": model,
            "messages": [{"role": "system", "content": _SYSTEM},
                         {"role": "user", "content": json.dumps(state, ensure_ascii=False)}],
            "stream": False,
            "format": "json",
            "options": {"temperature": 0.1, "num_predict": 80},
        }).encode("utf-8")
        req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            out = json.loads(resp.read())
        parsed = json.loads(out["message"]["content"])
        action = str(parsed.get("action", "")).strip().upper()
        spot = str(parsed.get("spot", "")).strip()
        reason = str(parsed.get("reason", ""))[:60]
    except Exception as e:
        return "HUNT_HERE", "", f"brain unavailable ({type(e).__name__})"

    if action not in ACTIONS:
        return "HUNT_HERE", "", "unclear reply, hunting here"
    if action == "GO_SPOT":
        # must name a real saved spot; tolerate a trailing ":detail" or quotes
        pick = spot.replace('"', "").replace("'", "").split(":")[0].strip()
        match = next((s for s in spots if s.lower() == pick.lower()), None)
        if match is None:
            return "HUNT_HERE", "", "named spot not in list, hunting here"
        return "GO_SPOT", match, reason
    return action, "", reason


def _base(url):
    return url.rsplit("/api/", 1)[0]


def ollama_running(url=OLLAMA_URL, timeout=2):
    """True if the Ollama server answers on its port."""
    try:
        with urllib.request.urlopen(_base(url) + "/api/tags", timeout=timeout) as resp:
            return resp.status == 200
    except Exception:
        return False


def _ollama_exe():
    """Path to Ollama: the tray app (starts the server the way the user does)
    if present, else the CLI, else whatever is on PATH. None if not found."""
    local = os.environ.get("LOCALAPPDATA", "")
    candidates = [
        os.path.join(local, "Programs", "Ollama", "ollama app.exe"),
        os.path.join(local, "Programs", "Ollama", "ollama.exe"),
        r"C:\Program Files\Ollama\ollama app.exe",
        r"C:\Program Files\Ollama\ollama.exe",
    ]
    for path in candidates:
        if path and os.path.isfile(path):
            return path
    found = shutil.which("ollama")
    return found


def start_ollama():
    """Launch Ollama (detached, no console) if it isn't running. Best-effort;
    returns True if it was started or is already up."""
    if ollama_running():
        return True
    exe = _ollama_exe()
    if not exe:
        print("AI: Ollama isn't installed where I can find it; start it yourself for AI Hunt.")
        return False
    try:
        # The tray app starts the server itself; the bare CLI needs "serve".
        args = [exe] if exe.lower().endswith("app.exe") else [exe, "serve"]
        flags = 0x00000008 | 0x08000000  # DETACHED_PROCESS | CREATE_NO_WINDOW
        subprocess.Popen(args, creationflags=flags, close_fds=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        print(f"AI: starting Ollama ({os.path.basename(exe)})...")
        return True
    except Exception as e:
        print(f"AI: couldn't start Ollama ({e}); start it yourself for AI Hunt.")
        return False


def ensure_ready(model=MODEL, url=OLLAMA_URL, start_wait=60):
    """On helper startup: make sure Ollama is running (start it if not) and
    gemma3 is loaded, so AI Hunt is ready. Best-effort and silent on failure -
    AI Hunt still falls back to plain hunting if the model never comes up."""
    try:
        if not ollama_running(url):
            if not start_ollama():
                return False
            deadline = time.monotonic() + start_wait
            while time.monotonic() < deadline and not ollama_running(url):
                time.sleep(2)
            if not ollama_running(url):
                print("AI: Ollama did not come up in time; AI Hunt will keep trying.")
                return False
        print(f"AI: loading {model} so AI Hunt is ready...")
        if warm_model(model, url):
            print(f"AI: {model} is loaded and ready.")
            return True
    except Exception as e:
        print(f"AI: could not get the model ready ({e}).")
    return False


SKILL_KINDS = ("attack", "debuff", "buff", "heal")


def generate_skillbook(class_name, keys, game="current retail Lineage 2", model=MODEL, url=OLLAMA_URL, timeout=90):
    """Ask gemma3 for a practical hunting rotation for `class_name` on the given
    `keys`, for `game` (the current RETAIL/official Lineage 2 by default, with
    its modern awakened classes - NOT Interlude). Returns a list of
    {key, name, kind, cooldown, mp_frac, needs_target, priority}, each validated,
    or [] on failure. The hotkey->skill layout is gemma3's best guess from the
    class; the player edits the saved file to match their real bar."""
    keys = [str(k).lower() for k in keys]
    system = (
        f"You are an expert on {game} - the official live/global servers and their modern classes "
        "(post-awakening), NOT the old Interlude/C6 chronicle. Given a character CLASS (the input may also "
        "name the server or game update) and a list of HOTKEYS, produce a practical solo-hunting skill "
        "rotation for that class in that version, using ONLY those hotkeys. For each skill give: key (one of "
        "the hotkeys), name (the real skill name as it is in the current retail game), kind (attack, debuff, "
        "buff or heal), cooldown (seconds, realistic), mp_frac (roughly what fraction of the MP bar 0..1 it "
        "costs), needs_target (true for things cast on an enemy, false for self-buffs/heals), priority "
        "(1 = cast first). Put the main damage skills first on the earliest keys and self-buffs on later keys. "
        "Use at most as many skills as there are hotkeys, and never invent a hotkey not in the list. "
        'Reply with ONLY JSON: {"skills":[{"key":"f1","name":"<real skill name>","kind":"attack","cooldown":3,'
        '"mp_frac":0.05,"needs_target":true,"priority":1}]}'
    )
    user = f"GAME: {game}\nCLASS: {class_name}\nHOTKEYS: {', '.join(keys)}"
    try:
        body = json.dumps({
            "model": model,
            "messages": [{"role": "system", "content": system}, {"role": "user", "content": user}],
            "stream": False, "format": "json", "options": {"temperature": 0.3, "num_predict": 600},
        }).encode("utf-8")
        req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            parsed = json.loads(json.loads(resp.read())["message"]["content"])
    except Exception:
        return []
    out = []
    for s in (parsed.get("skills") or []):
        try:
            key = str(s.get("key", "")).lower()
            kind = str(s.get("kind", "")).lower()
            if key not in keys or kind not in SKILL_KINDS:
                continue
            out.append({
                "key": key,
                "name": str(s.get("name", ""))[:40],
                "kind": kind,
                "cooldown": max(0.0, float(s.get("cooldown", 0) or 0)),
                "mp_frac": min(1.0, max(0.0, float(s.get("mp_frac", 0) or 0))),
                "needs_target": bool(s.get("needs_target", kind in ("attack", "debuff"))),
                "priority": int(s.get("priority", 99) or 99),
            })
        except (TypeError, ValueError):
            continue
    out.sort(key=lambda s: s["priority"])
    return out


def warm_model(model=MODEL, url=OLLAMA_URL, keep="10m", timeout=300):
    """Load the model into Ollama and reset its idle timer, so the next decision
    is a warm ~4s call rather than a cold 15-40s load. Best-effort; returns True
    if the model answered. Call it when AI-Hunt turns on and every ~2 minutes."""
    gen = url.rsplit("/api/", 1)[0] + "/api/generate"
    try:
        body = json.dumps({"model": model, "keep_alive": keep, "prompt": ""}).encode("utf-8")
        req = urllib.request.Request(gen, data=body, headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            resp.read()
        return True
    except Exception:
        return False


if __name__ == "__main__":
    import time
    spots = ["Dion Field", "Cruma Entrance", "Execution Grounds"]
    cases = [
        ("mobs around", {"place": "Near the Town of Dion", "hp_pct": 92, "mp_pct": 70,
                         "nearby_monsters": 7, "current_spot": "Dion Field", "spots": spots}),
        ("low hp/mp but mobs (must NOT rest)", {"place": "Near the Town of Dion", "hp_pct": 18, "mp_pct": 6,
                                                 "nearby_monsters": 5, "current_spot": "Dion Field", "spots": spots}),
        ("nothing to fight here", {"place": "Near the Town of Dion", "hp_pct": 90, "mp_pct": 65,
                                   "nearby_monsters": 0, "current_spot": None, "spots": spots}),
        ("no saved spots, empty area", {"place": "somewhere", "hp_pct": 88, "mp_pct": 60,
                                        "nearby_monsters": 0, "current_spot": None, "spots": []}),
    ]
    oks = 0
    for label, st in cases:
        t0 = time.time()
        action, spot, reason = decide_hunt(st)
        dt = time.time() - t0
        valid = action in ACTIONS and (action != "GO_SPOT" or spot in st["spots"])
        oks += valid
        print(f"[{'OK ' if valid else 'BAD'}] {label:28s} -> {action:9s} {('@'+spot) if spot else '':18s} {dt:4.1f}s | {reason}")
    print(f"\n{oks}/{len(cases)} valid decisions")
