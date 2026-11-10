"""Read the character's position straight from the game's memory - no /loc,
no OCR, no typing. Read-only and light-footed: it opens the game with the two
reading rights alone, never writes, loads nothing into it, and works its own
offsets out of the client's code at every start, so a client update is either
picked up or stopped with an error - never turned into wrong numbers.

    py -3.14 l2_reader.py <character name>            print X / Y / Z once
    py -3.14 l2_reader.py <character name> --watch     keep printing it
    py -3.14 l2_reader.py <character name> --dump       show the code it reads

Run as administrator: the game runs elevated, and Windows won't let a program
without it read an elevated process's memory.

Once, when the game starts (setup()):
 1. Find the right game process. Every window is titled "Lineage II"; they're
    told apart by the character name shown at the window's top-left corner -
    the same name the rest of the helper keys windows by (random_clicker).
 2. Open it with PROCESS_QUERY_INFORMATION | PROCESS_VM_READ only. Nothing
    else: no writing, nothing injected.
 3. Find where Engine.dll is loaded (the base moves every start - the module
    list gives it).
 4. Check the loaded Engine.dll is the same build as the file on disk (same
    PE timestamp and image size, memory vs. file). Only then can addresses
    taken from the file be trusted.
 5. Look up four exported names in the file: GEngine (the fixed starting
    point), UGameEngine::GetMyPawn, AActor::GetCollisionLocation and
    User::GetLocation.
 6. Read those three functions' code from the game's memory (on disk it's
    encrypted; in memory it's readable) and disassemble it to work out:
      - from GetMyPawn, the pointer path from GEngine to the character;
      - from the two position functions, the field offset of the position.
    The two must agree, or it stops.

Every reading (location()):
 - Walk the path from GEngine to the character afresh (the character object
   moves after a teleport, a zone change or a relog).
 - Read 12 bytes at character + <position field>: three floats, X, Y, Z.

To touch the game as little as possible: every read checks the page is plain
committed, readable memory first (VirtualQueryEx) and skips guarded or
no-access pages; the reader runs at idle priority and closes the handle when
done.
"""
import ctypes
import math
import os
import struct
import sys
from ctypes import wintypes as wt

# -- the offsets this was written against (today's client). They are NOT used
# as values - setup() derives its own from the code every start. They are only
# cross-checked against what it derives, so a mismatch shows up in --dump.
DOC_CHAIN = (0x58, 0x38, 0x00, 0x3C, 0x3DC)  # GEngine (deref) then add+deref each
DOC_POS = 0x1F4  # character + this = X (float), +4 = Y, +8 = Z

# The level's actor list (for seeing what's nearby). The ULevel pointer sits on
# the controller; its offset is found at runtime by the pawn-membership scan
# (robust to layout changes), the rest are the TArray/actor fields read out of
# ULevel::FindActorWithCreatureID and confirmed on this client.
ACTORS_DATA_OFF = 0x38   # ULevel + this = Actors.Data (array of AActor*)
ACTORS_COUNT_OFF = 0x3C  # ULevel + this = Actors.Count
ACTOR_CID_OFF = 0x58     # actor + this = creature id (-1 / 0 = not a spawned creature)
ACTOR_TYPE_OFF = 0x148   # actor + this = NPC template id (the "kind")
ACTOR_HP_OFF = 0x21c     # actor + this = current HP (float); 0 on a dead body
ACTOR_MAXHP_OFF = 0x218  # actor + this = max HP (float)

# The logged-in character's own name. The NCSoft overlay helper keeps it as an
# MSVC std::wstring in its data section, at a fixed module-relative address.
# Layout: +0x00 inline UTF-16 buffer OR a pointer (when capacity >= 8),
# +0x10 length (wchars), +0x14 capacity. Same RVA in every client of this build.
NAME_MODULE = "ncoverlay_helper32.dll"
NAME_RVA = 0x32e268

# Any object's name by its creature id: the client keeps a per-object record
# whose first dword is the creature id and which points to the object's name (a
# wide string) at TWO fields, 0xc8 and 0xd4, both holding the same name. Found
# by scanning for the id (read-only), since the record isn't reachable from the
# actor. Requiring both fields to agree rejects coincidental id-value matches.
# Same layout for players and NPCs.
OBJ_NAME_OFF = 0xc8
OBJ_NAME_OFF2 = 0xd4

MODULE = "Engine.dll"
# The exported symbols we need: (our key, name substrings all present in the
# mangled export). C++ methods are MSVC-mangled in the export table, so we
# match on substrings rather than the exact decorated name.
EXPORTS = {
    "GEngine": ("GEngine",),
    "GetMyPawn": ("GetMyPawn", "GameEngine"),
    "GetCollisionLocation": ("GetCollisionLocation",),
    "GetLocation": ("GetLocation", "User"),
}

# -- Win32
PROCESS_QUERY_INFORMATION = 0x0400
PROCESS_VM_READ = 0x0010
MEM_COMMIT = 0x1000
PAGE_GUARD = 0x100
PAGE_NOACCESS = 0x01
# Protections under which a page can be read (anything but execute-only and
# no-access, and never while guarded):
READABLE = 0x02 | 0x04 | 0x08 | 0x20 | 0x40 | 0x80  # R / RW / WC / XR / XRW / XWC
IDLE_PRIORITY_CLASS = 0x40
TH32CS_SNAPMODULE = 0x08
TH32CS_SNAPMODULE32 = 0x10

k32 = ctypes.WinDLL("kernel32", use_last_error=True)


class MODULEENTRY32W(ctypes.Structure):
    _fields_ = [("dwSize", wt.DWORD), ("th32ModuleID", wt.DWORD),
                ("th32ProcessID", wt.DWORD), ("GlblcntUsage", wt.DWORD),
                ("ProccntUsage", wt.DWORD), ("modBaseAddr", ctypes.c_void_p),
                ("modBaseSize", wt.DWORD), ("hModule", ctypes.c_void_p),
                ("szModule", ctypes.c_wchar * 256), ("szExePath", ctypes.c_wchar * 260)]


class MEMORY_BASIC_INFORMATION(ctypes.Structure):
    _fields_ = [("BaseAddress", ctypes.c_void_p), ("AllocationBase", ctypes.c_void_p),
                ("AllocationProtect", wt.DWORD), ("RegionSize", ctypes.c_size_t),
                ("State", wt.DWORD), ("Protect", wt.DWORD), ("Type", wt.DWORD)]


k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
k32.OpenProcess.restype = wt.HANDLE
k32.ReadProcessMemory.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p,
                                  ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
k32.ReadProcessMemory.restype = wt.BOOL
k32.VirtualQueryEx.argtypes = [wt.HANDLE, ctypes.c_void_p,
                               ctypes.POINTER(MEMORY_BASIC_INFORMATION), ctypes.c_size_t]
k32.VirtualQueryEx.restype = ctypes.c_size_t
k32.CreateToolhelp32Snapshot.argtypes = [wt.DWORD, wt.DWORD]
k32.CreateToolhelp32Snapshot.restype = wt.HANDLE
k32.Module32FirstW.argtypes = [wt.HANDLE, ctypes.POINTER(MODULEENTRY32W)]
k32.Module32FirstW.restype = wt.BOOL
k32.Module32NextW.argtypes = [wt.HANDLE, ctypes.POINTER(MODULEENTRY32W)]
k32.Module32NextW.restype = wt.BOOL
k32.IsWow64Process.argtypes = [wt.HANDLE, ctypes.POINTER(wt.BOOL)]
k32.IsWow64Process.restype = wt.BOOL
k32.CloseHandle.argtypes = [wt.HANDLE]
k32.SetPriorityClass.argtypes = [wt.HANDLE, wt.DWORD]
k32.GetCurrentProcess.restype = wt.HANDLE
INVALID_HANDLE = wt.HANDLE(-1).value


class ReaderError(RuntimeError):
    """Something that means the numbers can't be trusted - the reader stops
    rather than return a guess."""


def is_admin():
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def find_pid(name):
    """The PID of the game window whose character is `name`, reusing the
    helper's own window -> name mapping. Raises if there isn't exactly one."""
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    import random_clicker as r
    r.load_character_names()
    hwnd = r._window_of(name)
    if not hwnd:
        known = ", ".join(sorted(r.character_names.values())) or "none seen"
        raise ReaderError(f"no game window for a character called {name!r} (known: {known})")
    pid = r._window_pid(hwnd)
    if not pid:
        raise ReaderError(f"found the window for {name!r} but not its process")
    return pid


class Reader:
    """An open, read-only handle on one game process and the offsets worked
    out from its Engine.dll. Use as a context manager so the handle is closed.
    """

    def __init__(self, pid):
        self.pid = pid
        self.h = None
        self.psize = 4  # pointer size in the target (4 = 32-bit, set in open())
        self.mode32 = True
        self.engine_base = 0
        self.gengine_va = 0  # address of the global GEngine pointer
        self.chain = None  # offsets from GEngine to the character
        self.pos_off = None  # character + this = position (3 floats)
        self.pos_confirmed = None  # GetLocation read the position at the same offset
        self.func_va = {}  # name -> address of each looked-up export
        self.target_off = None  # controller + this = SelectedActor (the combat target); None if not found
        self._export_table = []  # (name, rva) from the file, for optional lookups
        self.level_off = None  # controller + this = ULevel (found by the pawn-membership scan)
        self._name_base = None  # cached base of NAME_MODULE (0 = looked, not loaded)
        self._cid_names = {}  # creature id -> resolved name (incl. None misses)

    # -- open / close
    def __enter__(self):
        self.open()
        return self

    def __exit__(self, *exc):
        self.close()

    def open(self):
        if not is_admin():
            raise ReaderError("not elevated - run the reader as administrator "
                              "(the game is elevated, so a normal program can't read it)")
        h = k32.OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ, False, self.pid)
        if not h:
            raise ReaderError(f"OpenProcess({self.pid}) failed: error {ctypes.get_last_error()} "
                              "(elevated? right process?)")
        self.h = h
        wow = wt.BOOL()
        if k32.IsWow64Process(h, ctypes.byref(wow)):
            self.mode32 = bool(wow.value)  # a 32-bit game on 64-bit Windows runs under WOW64
        self.psize = 4 if self.mode32 else 8
        # Idle priority: the reader never competes with the game for the CPU.
        try:
            k32.SetPriorityClass(k32.GetCurrentProcess(), IDLE_PRIORITY_CLASS)
        except Exception:
            pass

    def close(self):
        if self.h:
            k32.CloseHandle(self.h)
            self.h = None

    # -- raw reads (every one checks the page first)
    def _readable(self, addr, size):
        """Is [addr, addr+size) plain committed, readable memory (not guarded,
        not no-access)? Checked before every read so we never touch a guard
        page or trip a trap."""
        mbi = MEMORY_BASIC_INFORMATION()
        got = k32.VirtualQueryEx(self.h, addr, ctypes.byref(mbi), ctypes.sizeof(mbi))
        if got < ctypes.sizeof(mbi):
            return False
        if mbi.State != MEM_COMMIT:
            return False
        prot = mbi.Protect & 0xFF
        if prot & PAGE_GUARD or prot & PAGE_NOACCESS or not (prot & READABLE):
            return False
        end = (mbi.BaseAddress or 0) + mbi.RegionSize
        if addr + size > end:  # spans into the next region: check that one too
            return self._readable(end, addr + size - end)
        return True

    def read(self, addr, size):
        """`size` bytes at `addr`, or None if the page isn't readable."""
        if not addr or not self._readable(addr, size):
            return None
        buf = (ctypes.c_char * size)()
        n = ctypes.c_size_t(0)
        if not k32.ReadProcessMemory(self.h, addr, buf, size, ctypes.byref(n)):
            return None
        return buf.raw[:n.value] if n.value == size else None

    def read_ptr(self, addr):
        """A pointer at `addr` (4 or 8 bytes by the target's bitness)."""
        b = self.read(addr, self.psize)
        return int.from_bytes(b, "little") if b else None

    # -- locate Engine.dll and confirm the build
    def find_module(self, name=MODULE):
        """(base, image size, on-disk path) of a loaded module, by name."""
        snap = k32.CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, self.pid)
        if snap == INVALID_HANDLE:
            raise ReaderError(f"module snapshot failed: error {ctypes.get_last_error()}")
        try:
            me = MODULEENTRY32W()
            me.dwSize = ctypes.sizeof(me)
            ok = k32.Module32FirstW(snap, ctypes.byref(me))
            while ok:
                if me.szModule.lower() == name.lower():
                    return int(me.modBaseAddr or 0), int(me.modBaseSize), me.szExePath
                ok = k32.Module32NextW(snap, ctypes.byref(me))
        finally:
            k32.CloseHandle(snap)
        raise ReaderError(f"{name} isn't loaded in process {self.pid}")

    def _pe_stamp_size_in_memory(self, base):
        """(TimeDateStamp, SizeOfImage) read from the PE header in the game's
        memory - the fields are at fixed offsets for both PE32 and PE32+."""
        head = self.read(base, 0x400)
        if not head or head[:2] != b"MZ":
            raise ReaderError("couldn't read the module's PE header from memory")
        e_lfanew = struct.unpack_from("<I", head, 0x3C)[0]
        if head[e_lfanew:e_lfanew + 4] != b"PE\0\0":
            raise ReaderError("the module's PE signature is wrong in memory")
        stamp = struct.unpack_from("<I", head, e_lfanew + 8)[0]       # FileHeader.TimeDateStamp
        size = struct.unpack_from("<I", head, e_lfanew + 24 + 56)[0]  # OptionalHeader.SizeOfImage
        return stamp, size

    def verify_build(self, base, image_size, path):
        """The loaded Engine.dll must be the exact build of the file on disk,
        or offsets taken from the file are worthless. Compare the PE timestamp
        and image size, memory against file."""
        import pefile
        if not os.path.exists(path):
            raise ReaderError(f"the file on disk isn't where the module list says: {path}")
        pe = pefile.PE(path, fast_load=True)
        try:
            disk_stamp = pe.FILE_HEADER.TimeDateStamp
            disk_size = pe.OPTIONAL_HEADER.SizeOfImage
        finally:
            pe.close()
        mem_stamp, mem_size = self._pe_stamp_size_in_memory(base)
        if (disk_stamp, disk_size) != (mem_stamp, mem_size) or image_size != disk_size:
            raise ReaderError(
                "the loaded Engine.dll is NOT the file on disk "
                f"(memory stamp/size 0x{mem_stamp:08X}/{mem_size}, "
                f"file 0x{disk_stamp:08X}/{disk_size}, module size {image_size}) "
                "- update the on-disk Engine.dll to match the running client")
        return disk_stamp

    def find_exports(self, path):
        """Resolve each name in EXPORTS to its address in the game's memory,
        via the file's export table. Raises if any is missing."""
        import pefile
        pe = pefile.PE(path, fast_load=True)
        try:
            pe.parse_data_directories(directories=[pefile.DIRECTORY_ENTRY["IMAGE_DIRECTORY_ENTRY_EXPORT"]])
            exports = getattr(pe, "DIRECTORY_ENTRY_EXPORT", None)
            table = []
            for exp in exports.symbols if exports else ():
                if exp.name:
                    table.append((exp.name.decode("latin-1", "replace"), exp.address))
        finally:
            pe.close()
        if not table:
            raise ReaderError(f"{os.path.basename(path)} has no named exports")
        self._export_table = table
        out = {}
        for key, needles in EXPORTS.items():
            hits = [(nm, rva) for nm, rva in table if all(n in nm for n in needles)]
            if not hits:
                raise ReaderError(f"export for {key} not found (looked for all of {needles})")
            hits.sort(key=lambda h: len(h[0]))  # the plainest match first
            out[key] = self.engine_base + hits[0][1]
        return out

    # -- derive the offsets from the (decrypted) code in memory
    def derive(self):
        """Read the three functions' code from memory, disassemble, and work
        out the pointer path (from GetMyPawn) and the position field (from
        AActor::GetCollisionLocation, cross-checked against User::GetLocation).
        Fails closed if the authoritative read can't be found."""
        try:
            import capstone
        except ImportError:
            raise ReaderError("capstone isn't installed (pip install capstone) - needed to "
                              "read the offsets from the client's code")
        md = capstone.Cs(capstone.CS_ARCH_X86,
                         capstone.CS_MODE_32 if self.mode32 else capstone.CS_MODE_64)
        md.detail = True
        self.chain = self._derive_chain(md, capstone)
        self.pos_off, self.pos_confirmed = self._derive_pos(md, capstone)

    def _code(self, name, length=0x400):
        va = self.func_va[name]
        code = self.read(va, length)
        if not code:
            raise ReaderError(f"couldn't read {name}'s code at 0x{va:X} "
                              "(wrong build, or the page is protected)")
        return va, code

    def _derive_chain(self, md, capstone):
        """The ordered pointer offsets from the engine to the character, read
        out of GetMyPawn. It's a thiscall method on the engine, so `this` (the
        engine, = *GEngine) arrives in ECX/RCX; we follow it - through register
        copies and stack spills - collecting each `mov reg, [reg+disp]`
        dereference until the pawn is returned. `test`/`je` null-checks are
        ignored; the linear scan takes the success (fall-through) path."""
        X = capstone.x86
        va, code = self._code("GetMyPawn")
        this_reg = X.X86_REG_ECX if self.mode32 else X.X86_REG_RCX
        follow = {this_reg}  # registers currently holding the chain pointer
        slots = set()        # [esp/ebp+disp] stack slots it was spilled to
        chain = []
        for ins in md.disasm(code, va):
            if ins.id in (X.X86_INS_RET, X.X86_INS_RETF):
                break
            if ins.id == X.X86_INS_CALL:
                follow.discard(X.X86_REG_EAX)  # a call clobbers the return reg
                continue
            if ins.id not in (X.X86_INS_MOV, X.X86_INS_LEA) or len(ins.operands) < 2:
                continue
            dst, src = ins.operands[0], ins.operands[1]
            if src.type == X.X86_OP_MEM:
                base = src.mem.base
                if base and base in follow:  # deref of the chain pointer
                    if ins.id == X.X86_INS_MOV:
                        chain.append(src.mem.disp & 0xFFFFFFFF)
                    follow = {dst.reg} if dst.type == X.X86_OP_REG else set()
                    continue
                slot = self._slot(src, X)
                if slot and slot in slots and dst.type == X.X86_OP_REG:  # reload from a spill
                    follow.add(dst.reg)
                    continue
            if dst.type == X.X86_OP_MEM and src.type == X.X86_OP_REG and src.reg in follow:
                slot = self._slot(dst, X)  # spill to the stack
                if slot:
                    slots.add(slot)
                continue
            if dst.type == X.X86_OP_REG and src.type == X.X86_OP_REG and src.reg in follow:
                follow.add(dst.reg)  # copy to another register
                continue
            # the pointer was overwritten in a register we were following
            if dst.type == X.X86_OP_REG and dst.reg in follow and not (
                    src.type == X.X86_OP_REG and src.reg in follow):
                follow.discard(dst.reg)
        if not chain:
            raise ReaderError("no pointer chain found in GetMyPawn's code "
                              "(wrong build, or the pattern changed) - run with --dump")
        return tuple(chain)

    def _pos_candidates(self, md, capstone, name, length, max_rets):
        """Base offsets off some object pointer at which this function reads a
        contiguous 12-byte run (an X/Y/Z vector) - gathered over its body
        (through `max_rets` return instructions, so both of GetLocation's
        branches are covered but we don't read on into the next function),
        whatever instruction reads them (movq, movss, fld, plain mov). Reads
        off the stack frame (esp/ebp) are ignored."""
        X = capstone.x86
        va, code = self._code(name, length)
        reads = {}  # base register -> set of byte offsets it reads
        rets = 0
        for ins in md.disasm(code, va):
            ops = ins.operands
            for i, op in enumerate(ops):
                if op.type != X.X86_OP_MEM:
                    continue
                if i == 0 and len(ops) >= 2:
                    continue  # the destination operand is written, not read
                m = op.mem
                if not m.base or m.index:
                    continue
                if m.base in (X.X86_REG_ESP, X.X86_REG_EBP, X.X86_REG_RSP, X.X86_REG_RBP):
                    continue
                size = op.size or 4
                if size not in (4, 8, 12, 16):
                    continue
                offs = reads.setdefault(m.base, set())
                disp = m.disp & 0xFFFFFFFF
                offs.update(range(disp, disp + size))
            if ins.id in (X.X86_INS_RET, X.X86_INS_RETF):
                rets += 1
                if rets >= max_rets:
                    break
        cands = set()
        for offs in reads.values():
            for d in offs:
                if all((d + k) in offs for k in range(12)):
                    cands.add(d)
        return cands

    def _derive_pos(self, md, capstone):
        """The character's position field. AActor::GetCollisionLocation reads
        it straight off the actor (the pawn GetMyPawn returns), so it's the
        authority; User::GetLocation reads a position too (off the pawn in one
        branch, a fallback object in another) and is used to confirm. Returns
        (offset, confirmed-by-GetLocation)."""
        prim = self._pos_candidates(md, capstone, "GetCollisionLocation", 0x60, 1)
        if not prim:
            raise ReaderError("couldn't find the X/Y/Z read in GetCollisionLocation's code "
                              "- run with --dump and send me the disassembly")
        off = min(prim)
        sec = self._pos_candidates(md, capstone, "GetLocation", 0x160, 2)
        return off, off in sec

    @staticmethod
    def _slot(op, X):
        """A stack slot key (base register, displacement) for a [esp/ebp+disp]
        operand, or None."""
        if op.mem.base in (X.X86_REG_ESP, X.X86_REG_EBP, X.X86_REG_RSP, X.X86_REG_RBP):
            return (op.mem.base, op.mem.disp)
        return None

    # -- bring it together
    def prepare(self):
        """Steps 3-5: locate Engine.dll, confirm the build, resolve the
        exports. Call after open(); needed before derive() or a dump."""
        base, image_size, path = self.find_module()
        self.engine_base = base
        self.verify_build(base, image_size, path)
        self.func_va = self.find_exports(path)
        self.gengine_va = self.func_va["GEngine"]
        return self

    def setup(self):
        """Steps 3-6: prepare, then derive the offsets. Call once after open()."""
        self.prepare()
        self.derive()
        try:
            self._derive_target()  # optional: the combat target - position still works without it
        except Exception:
            self.target_off = None
        return self

    def _derive_target(self):
        """The field offset of the combat target (SelectedActor) on the player
        controller, read out of AController::GetSelectedActor's code (a single
        `mov eax, [ecx + off]`). Leaves target_off None if the export isn't there."""
        import capstone
        hits = [(nm, rva) for nm, rva in self._export_table if "GetSelectedActor" in nm]
        if not hits:
            return
        hits.sort(key=lambda h: len(h[0]))
        va = self.engine_base + hits[0][1]
        code = self.read(va, 0x60)
        if not code:
            return
        md = capstone.Cs(capstone.CS_ARCH_X86, capstone.CS_MODE_32 if self.mode32 else capstone.CS_MODE_64)
        md.detail = True
        X = capstone.x86
        this_reg = X.X86_REG_ECX if self.mode32 else X.X86_REG_RCX
        for ins in md.disasm(code, va):
            if ins.id in (X.X86_INS_RET, X.X86_INS_RETF):
                break
            if ins.id == X.X86_INS_MOV and len(ins.operands) == 2:
                dst, src = ins.operands
                if dst.type == X.X86_OP_REG and src.type == X.X86_OP_MEM \
                        and src.mem.base == this_reg and (src.mem.disp & 0xFFFFFFFF) > 0x40:
                    self.target_off = src.mem.disp & 0xFFFFFFFF
                    return

    def character(self):
        """Walk GEngine -> character afresh and return the character object's
        address, or None if the path breaks (teleport mid-read, say)."""
        p = self.read_ptr(self.gengine_va)  # the global holds the engine pointer
        for off in self.chain:
            if not p:
                return None
            p = self.read_ptr(p + off)
        return p or None

    def location(self):
        """(X, Y, Z) now, or None. Walks from GEngine every time."""
        ch = self.character()
        if not ch:
            return None
        b = self.read(ch + self.pos_off, 12)
        if not b:
            return None
        return struct.unpack("<fff", b)

    def controller(self):
        """The player controller's address: the GEngine->character path stops
        one step short of the pawn (the last offset is the controller's Pawn
        field), so the controller is the chain without that last step."""
        p = self.read_ptr(self.gengine_va)
        for off in self.chain[:-1]:
            if not p:
                return None
            p = self.read_ptr(p + off)
        return p or None

    def target(self):
        """The address of the combat target (SelectedActor), or None if there's
        no target (or the offset wasn't found)."""
        if self.target_off is None:
            return None
        c = self.controller()
        if not c:
            return None
        return self.read_ptr(c + self.target_off) or None

    def has_target(self):
        """True if a combat target is selected right now."""
        return self.target() is not None

    def target_type(self):
        """The NPC template id ('kind') of the current target, or None."""
        t = self.target()
        return self._i(t + ACTOR_TYPE_OFF) if t else None

    def _f(self, addr):
        b = self.read(addr, 4)
        return struct.unpack("<f", b)[0] if b else None

    def target_hp(self):
        """(current, max) HP of the current target as floats, or None."""
        t = self.target()
        if not t:
            return None
        cur = self._f(t + ACTOR_HP_OFF)
        if cur is None:
            return None
        return (cur, self._f(t + ACTOR_MAXHP_OFF))

    def target_dead(self):
        """True if the current target is a corpse (no HP left), False if it
        still has HP, None if it can't be read. A live creature always has
        current HP > 0; a dead body (and a cleared object) reads 0 here."""
        hp = self.target_hp()
        if hp is None:
            return None
        return hp[0] <= 0.0

    def own_name(self):
        """This client's own logged-in character name, read from the NCSoft
        overlay helper's data (an MSVC std::wstring at a fixed module RVA), or
        None if it can't be read. Deterministic and read-only; survives
        teleports/relogs since it's the overlay's copy of the login name."""
        if self._name_base is None:
            try:
                self._name_base = self.find_module(NAME_MODULE)[0] or 0
            except Exception:
                self._name_base = 0
        if not self._name_base:
            return None
        obj = self._name_base + NAME_RVA
        size = self._i(obj + 0x10)      # _Mysize (length in wchars)
        cap = self._i(obj + 0x14)       # _Myres (capacity)
        if size is None or cap is None or not (0 < size <= 64):
            return None
        data = self.read_ptr(obj) if cap >= 8 else obj  # SSO: inline vs pointer
        if not data:
            return None
        b = self.read(data, size * 2)
        if not b:
            return None
        try:
            name = b.decode("utf-16-le")
        except Exception:
            return None
        return name or None

    def own_cid(self):
        """This client's own character creature id, or None."""
        ch = self.character()
        return self._i(ch + ACTOR_CID_OFF) if ch else None

    # -- resolve any object's name (player or NPC) from its creature id.
    # The client keeps a per-object record in the heap whose first dword is the
    # creature id and which holds a pointer to the object's name (a wide string)
    # at OBJ_NAME_OFF. The record isn't reachable from the actor, so it's found
    # by scanning committed memory for the id - read-only, no injection. Names
    # are cached per id so the scan runs only once per new object.
    def _iter_regions(self):
        """(base, size) of every committed, readable, non-guarded region."""
        addr = 0
        mbi = MEMORY_BASIC_INFORMATION()
        while addr < 0x7FFF0000:
            if not k32.VirtualQueryEx(self.h, ctypes.c_void_p(addr),
                                      ctypes.byref(mbi), ctypes.sizeof(mbi)):
                break
            base = mbi.BaseAddress or 0
            size = mbi.RegionSize or 0x1000
            prot = mbi.Protect & 0xFF
            if mbi.State == MEM_COMMIT and (prot & READABLE) and not (prot & PAGE_GUARD):
                yield base, size
            addr = base + size

    def _name_at(self, p):
        """A name-looking wide string at pointer `p`, or None."""
        if not p:
            return None
        b = self.read(p, 50)
        if not b:
            return None
        s = b.decode("utf-16-le", "replace").split("\x00", 1)[0]
        if 1 <= len(s) <= 24 and any(c.isalpha() for c in s) \
                and all(c.isalnum() or c in " _-'" for c in s):
            return s
        return None

    def name_for_cid(self, cid):
        """The name of the object (player or NPC) with creature id `cid`, read
        from the client's per-object record (first dword = cid, name pointer at
        OBJ_NAME_OFF). None if it can't be found. Cached per id; the first
        lookup of an id does a full read-only memory scan (~0.2-2.5 s)."""
        if cid is None:
            return None
        cid &= 0xFFFFFFFF
        if cid in self._cid_names:
            return self._cid_names[cid]
        needle = struct.pack("<I", cid)
        found = None
        for base, size in self._iter_regions():
            off = 0
            while off < size and found is None:
                chunk = min(size - off, 1 << 20)
                b = self.read(base + off, chunk)
                if b:
                    i = b.find(needle)
                    while i != -1:
                        a = base + off + i
                        if a % 4 == 0:
                            # A real object record names the object at both
                            # fields; require them to agree so a chance id-value
                            # collision (which rarely has two matching names)
                            # can't yield a wrong name.
                            n1 = self._name_at(self.read_ptr(a + OBJ_NAME_OFF))
                            if n1 and n1 == self._name_at(self.read_ptr(a + OBJ_NAME_OFF2)):
                                found = n1
                                break
                        i = b.find(needle, i + 1)
                off += chunk
            if found is not None:
                break
        if len(self._cid_names) > 4000:
            self._cid_names.clear()
        self._cid_names[cid] = found
        return found

    def enumerate_names(self):
        """{creature id: name} for every object the client currently knows
        (players and NPCs), from a read-only, numpy-vectorised scan of the
        object-record pool (cid at +0; the name is an FString pointer at +0xc8
        with its length at +0xcc, twinned at +0xd4/+0xd8). Heavy (~a few
        seconds) - call it periodically, not every frame. {} if numpy is
        missing or nothing matched."""
        try:
            import numpy as np
        except Exception:
            return {}
        LO, HI = 0x40000000, 0x60000000          # observed object-id range
        PLO, PHI = 0x00100000, 0x7FFFFFFF         # plausible pointer range
        I_P1, I_L1, I_P2, I_L2 = 0x32, 0x33, 0x35, 0x36  # 0xc8,0xcc,0xd4,0xd8 / 4
        SPAN = 0xe0
        out = {}
        CH = 32 << 20
        for base, size in self._iter_regions():
            off = 0
            while off < size:
                buf = self.read(base + off, min(CH + SPAN, size - off))
                if buf and len(buf) >= SPAN:
                    a = np.frombuffer(buf, np.uint32, count=len(buf) // 4)
                    M = len(a) - (SPAN // 4)
                    if M > 0:
                        cid = a[0:M]; p1 = a[I_P1:I_P1 + M]; l1 = a[I_L1:I_L1 + M]
                        p2 = a[I_P2:I_P2 + M]; l2 = a[I_L2:I_L2 + M]
                        mask = ((cid >= LO) & (cid < HI) & (l1 >= 1) & (l1 <= 24)
                                & (l1 == l2) & (p1 > PLO) & (p1 < PHI)
                                & (p2 > PLO) & (p2 < PHI))
                        for i in np.nonzero(mask)[0]:
                            n1 = self._name_at(int(a[i + I_P1]))
                            if n1 and n1 == self._name_at(int(a[i + I_P2])):
                                out[int(a[i])] = n1
                off += CH
        return out

    def nearby_named(self, names, radius=None):
        """[(distance, name, is_player, cid)] for spawned actors whose cid is in
        the `names` map (cid->name, e.g. from enumerate_names), nearest first.
        Cheap: no scan, just the live actor list."""
        me = self.character()
        if not me:
            return []
        my_class = self.read_ptr(me)
        loc = self.location()
        if not loc:
            return []
        out = []
        for a in self.actors():
            cid = self._i(a + ACTOR_CID_OFF)
            if cid in (None, -1, 0):
                continue
            nm = names.get(cid & 0xFFFFFFFF)
            if not nm:
                continue
            b = self.read(a + self.pos_off, 12)
            if not b:
                continue
            d = math.dist(struct.unpack("<fff", b)[:2], loc[:2])
            if radius is not None and d > radius:
                continue
            out.append((d, nm, self.read_ptr(a) == my_class, cid & 0xFFFFFFFF))
        out.sort(key=lambda t: t[0])
        return out

    def target_cid(self):
        """The current target's creature id (object id), or None."""
        t = self.target()
        return self._i(t + ACTOR_CID_OFF) if t else None

    def target_name(self):
        """The current target's name (player or NPC), or None. Read-only."""
        return self.name_for_cid(self.target_cid())

    def _record_name(self, rec):
        """If `rec` is an object record, its name (both name fields agree), else
        None."""
        n1 = self._name_at(self.read_ptr(rec + OBJ_NAME_OFF))
        return n1 if n1 and n1 == self._name_at(self.read_ptr(rec + OBJ_NAME_OFF2)) else None

    def _actor_cids(self):
        """The creature ids of every spawned actor right now (a set)."""
        out = set()
        for a in self.actors():
            c = self._i(a + ACTOR_CID_OFF)
            if c not in (None, 0, -1):
                out.add(c & 0xFFFFFFFF)
        return out

    def cid_for_name(self, name):
        """The creature id (object id) of a currently-visible object named
        `name`, or None. Finds the name string, then the object record that
        points to it (name at +0xc8/+0xd4, cid at +0), and accepts the cid only
        if it belongs to a live actor - that rejects coincidental id-value
        collisions and stale records. Read-only, but a memory scan: call it when
        adding a watch, not in a tight loop."""
        if not name:
            return None
        nb = name.encode("utf-16-le")
        # the name string's address(es), null-terminated (whole names only)
        saddrs = []
        for base, size in self._iter_regions():
            off = 0
            while off < size:
                chunk = min(size - off, 1 << 20)
                b = self.read(base + off, chunk)
                if b:
                    i = b.find(nb)
                    while i != -1:
                        a = base + off + i
                        if self.read(a + len(nb), 2) == b"\x00\x00":
                            saddrs.append(a)
                        i = b.find(nb, i + 1)
                off += chunk
                if len(saddrs) >= 4000:
                    break
            if len(saddrs) >= 4000:
                break
        if not saddrs:
            return None
        live = self._actor_cids()
        keys = {struct.pack("<I", s) for s in saddrs}
        # a pointer to one of those strings that is a record's name field, whose
        # record's cid is a live actor
        for base, size in self._iter_regions():
            off = 0
            while off < size:
                chunk = min(size - off, 1 << 20)
                b = self.read(base + off, chunk)
                if b:
                    for key in keys:
                        i = b.find(key)
                        while i != -1:
                            pa = base + off + i
                            if pa % 4 == 0:
                                for fo in (OBJ_NAME_OFF, OBJ_NAME_OFF2):
                                    rec = pa - fo
                                    cb = self.read(rec, 4)
                                    if not cb:
                                        continue
                                    cid = struct.unpack("<I", cb)[0]
                                    if cid in live and self._record_name(rec) == name:
                                        return cid
                            i = b.find(key, i + 1)
                off += chunk
        return None

    # -- the level's actor list (what's nearby)
    def _i(self, addr):
        b = self.read(addr, 4)
        return int.from_bytes(b, "little", signed=True) if b else None

    def level(self):
        """The ULevel pointer (holds the actor list). Its offset on the
        controller is found once by scanning for the field whose Actors array
        contains our own pawn, then cached."""
        c = self.controller()
        if not c:
            return None
        if self.level_off is not None:
            return self.read_ptr(c + self.level_off)
        pawn = self.read_ptr(c + self.chain[-1])
        if not pawn:
            return None
        for o in range(0, 0x900, 4):
            v = self.read_ptr(c + o)
            if not v or v < 0x10000:
                continue
            cnt = self._i(v + ACTORS_COUNT_OFF)
            if cnt is None or not (1 <= cnt <= 30000):
                continue
            data = self.read_ptr(v + ACTORS_DATA_OFF)
            if not data or not self.read_ptr(data):
                continue
            for i in range(min(cnt, 3000)):
                if self.read_ptr(data + i * 4) == pawn:
                    self.level_off = o
                    return v
        return None

    def actors(self):
        """Every actor-pointer in the level's list (non-null)."""
        lvl = self.level()
        if not lvl:
            return []
        cnt = self._i(lvl + ACTORS_COUNT_OFF)
        data = self.read_ptr(lvl + ACTORS_DATA_OFF)
        if not cnt or not data:
            return []
        out = []
        for i in range(min(cnt, 5000)):
            a = self.read_ptr(data + i * 4)
            if a:
                out.append(a)
        return out

    def actor_info(self, a):
        """{addr, cid, type, pos} for one actor (pos is (x,y,z) or None)."""
        b = self.read(a + self.pos_off, 12)
        return {"addr": a, "cid": self._i(a + ACTOR_CID_OFF),
                "type": self._i(a + ACTOR_TYPE_OFF),
                "pos": struct.unpack("<fff", b) if b else None}

    def nearby(self, origin=None, radius=None, types=None):
        """Spawned creatures near `origin` (default: me), nearest first, as
        [(distance, info)]. Skips non-creatures (cid -1/0). `types`: keep only
        these NPC template ids. `radius`: keep only within this distance."""
        me = origin
        if me is None:
            loc = self.location()
            me = loc[:2] if loc else None
        out = []
        for a in self.actors():
            info = self.actor_info(a)
            if info["cid"] in (None, -1, 0) or not info["pos"]:
                continue
            if types is not None and info["type"] not in types:
                continue
            d = math.dist(info["pos"][:2], me) if me else 0.0
            if radius is not None and d > radius:
                continue
            out.append((d, info))
        out.sort(key=lambda t: t[0])
        return out

    def target_player(self):
        """If the current target is another player: {cid, dist} (its object id and
        distance from us). None if there's no target or it isn't a player."""
        t = self.target()
        me = self.character()
        if not t or not me:
            return None
        if self.read_ptr(t) != self.read_ptr(me):  # different class = not a player
            return None
        b = self.read(t + self.pos_off, 12)
        loc = self.location()
        dist = math.dist(struct.unpack("<fff", b)[:2], loc[:2]) if (b and loc) else None
        return {"cid": self._i(t + ACTOR_CID_OFF), "dist": dist}

    def players_near(self, radius=None):
        """Other player characters near me, nearest first, as [(distance, info)].
        A player is an actor whose class pointer (the vtable at offset 0) matches
        our own character's - monsters and NPCs have a different class. `radius`:
        keep only those within this many world units."""
        me = self.character()
        if not me:
            return []
        my_class = self.read_ptr(me)
        loc = self.location()
        if not my_class or not loc:
            return []
        here = loc[:2]
        out = []
        for a in self.actors():
            if a == me or self.read_ptr(a) != my_class:
                continue  # self, or not a player (different class)
            b = self.read(a + self.pos_off, 12)
            if not b:
                continue
            p = struct.unpack("<fff", b)
            d = math.dist(p[:2], here)
            if radius is not None and d > radius:
                continue
            out.append((d, {"addr": a, "cid": self._i(a + ACTOR_CID_OFF), "pos": p}))
        out.sort(key=lambda t: t[0])
        return out


def setup(name=None, pid=None):
    """Open the game for `name` (or an explicit `pid`) and work everything
    out. Returns a ready Reader (remember to close it, or use `with`)."""
    reader = Reader(pid if pid else find_pid(name))
    reader.open()
    try:
        reader.setup()
    except Exception:
        reader.close()
        raise
    return reader


def _dump(reader):
    """Print what prepare() found: the module, each export's address, the
    disassembly of the three functions, and whatever the derivation makes of
    them (or why it can't) - so the extraction can be checked against a real
    client. Does NOT require derive() to have succeeded."""
    import capstone
    print(f"process {reader.pid}  ({'32' if reader.mode32 else '64'}-bit)")
    print(f"{MODULE} base 0x{reader.engine_base:X}")
    for key, va in reader.func_va.items():
        print(f"  {key:22} 0x{va:X}  (rva 0x{va - reader.engine_base:X})")
    md = capstone.Cs(capstone.CS_ARCH_X86,
                     capstone.CS_MODE_32 if reader.mode32 else capstone.CS_MODE_64)
    for name in ("GetMyPawn", "GetCollisionLocation", "GetLocation"):
        va = reader.func_va[name]
        code = reader.read(va, 0x160) or b""
        print(f"\n--- {name} @ 0x{va:X}  ({len(code)} bytes read) ---")
        rets = 0
        for ins in md.disasm(code, va):
            print(f"  0x{ins.address:X}:  {ins.bytes.hex():20} {ins.mnemonic:8} {ins.op_str}")
            if ins.mnemonic.startswith("ret"):
                rets += 1
                if rets >= 2:  # show both branches (GetLocation has two)
                    break
    print("\n--- derivation ---")
    try:
        reader.derive()
        print(f"chain: {', '.join('0x%X' % o for o in reader.chain)}  (documented: "
              f"{', '.join('0x%X' % o for o in DOC_CHAIN)})")
        print(f"position field: 0x{reader.pos_off:X}  (documented: 0x{DOC_POS:X})  "
              f"confirmed by GetLocation: {reader.pos_confirmed}")
    except ReaderError as e:
        print(f"FAILED: {e}")


def main(argv):
    args = [a for a in argv if not a.startswith("--")]
    flags = {a for a in argv if a.startswith("--")}
    if not args:
        print(__doc__)
        return 2
    if not is_admin():
        print("run the reader as administrator (the game is elevated).", file=sys.stderr)
        return 1
    try:
        if "--dump" in flags:
            with Reader(find_pid(args[0])) as reader:  # __enter__ opens it
                reader.prepare()
                _dump(reader)
            return 0
        with setup(name=args[0]) as reader:
            if "--watch" in flags:
                import time
                while True:
                    loc = reader.location()
                    print("  ".join(f"{v:10.1f}" for v in loc) if loc else "(no position)")
                    time.sleep(0.5)
            loc = reader.location()
            if loc is None:
                print("(no position - is the character in the world?)")
                return 1
            print("X / Y / Z:  " + "  ".join(f"{v:.1f}" for v in loc))
            return 0
    except ReaderError as e:
        print(f"stopped: {e}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
