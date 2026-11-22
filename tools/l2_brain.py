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
