#!/usr/bin/env python3
"""Build an MHGURecomp Japanese text partial-archive mod from a user-provided MHXX NSP.

This tool never ships or fetches game files or keys. It extracts text (GMD) and
optional font (GFD/texture) entries from your own MHXX dump and writes a clean
partial-archive overlay compatible with MHGURecomp's nativeNX/partial/ loader
and Ryujinx's Partial Archives Forge plugin:

    <out>/romfs/nativeNX/partial/mhxx_jp/<path>.arc

Entries present only in MHGU (for example, region-specific event quests) are
intentionally omitted from the partial archive so MHGURecomp preserves their
original English text cleanly.

Examples:
    # From MHXX NSP (requires nstool or hactool + prod.keys):
    python tools/mhxx_jp_text.py \\
        --nsp MHXX_base.nsp \\
        --update-nsp MHXX_1.4.0_update.nsp \\
        --keys ~/.switch/prod.keys \\
        --mhgu-romfs ./data/romfs \\
        --out ./mods/MHXX-Japanese

    # From an already-extracted MHXX RomFS folder:
    python tools/mhxx_jp_text.py \\
        --mhxx-romfs /path/to/mhxx/romfs \\
        --mhgu-romfs ./data/romfs \\
        --out ./mods/MHXX-Japanese

    # Inspect what would be mapped without writing any files:
    python tools/mhxx_jp_text.py \\
        --mhxx-romfs /path/to/mhxx/romfs \\
        --mhgu-romfs ./data/romfs \\
        --dry-run
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

# Reuse tools/mtarc.py when placed inside MHGURecomp/tools/.
_SCRIPT_DIR = Path(__file__).resolve().parent
if str(_SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPT_DIR))

try:
    import mtarc  # type: ignore

    _HAS_MTARC = True
except ImportError:
    _HAS_MTARC = False

ARC_MAGIC = b"ARC\0"
GMD_MAGIC = b"GMD\0"
GFD_MAGIC = b"GFD\0"
GUI_MAGIC = b"GUI\0"
TEX_MAGIC = b"TEX\0"
# Only rGUIMessage (0x242bb29a) entries are real localized text tables.
# Binary gameplay tables (table\itemData, table\skillData, table\researchReinforce,
# table\itemCategoryTypeData, otomo\support\spt_act_base, etc.) can also begin
# with GMD\0 magic and must never be copied over MHGU data tables.
GMD_TYPE_HASH = 0x242BB29A
# Confirmed MHGU-crashing .gui basenames kept untouched from MHGU.
GUI_CONFIRMED_CRASH = {
    "shop_preview",
    "hud1_item",
    "hud_ny1",
    "custom_panel",
}
# .gui basenames to force-include from MHXX even if they hit SWITCH_NODE_MARKERS.
GUI_FORCE_INCLUDE = {
    "employ",
}
# Substrings indicating MHGU-exclusive Switch control nodes inside a .gui file.
SWITCH_NODE_MARKERS = ("zlzr", "_lr", "hd_custom_pnl2", "hd_hunt_")
# MHXX window_notice has slightly tighter vertical padding / offset on 1-line
# floating notice banners (e.g. Hunter Rank Up) than MHGU; keep MHGU's copy.
SKIP_GUI_SUBSTRINGS = ("window_notice",)
GUI_TEX_HINTS = ("gui/",)
DIALOG_GUI_HINTS = (
    "window_dialog",
    "window_notice",
    "window_kaiwa",
    "window_quest",
    "window_main",
    "window_stop",
    "window_sub",
    "window_bg",
)
ARC_ENTRY_SIZE = 80
SIZE_MASK = 0x1FFFFFFF

# Language directory segments (eng\..., jpn\...) and suffixes (_eng, _jpn) in MT Framework paths.
LANG_DIR_RE = re.compile(r"(^|/)(?:jpn|eng|jp|en|loc)/", re.IGNORECASE)
LANG_SUFFIX_RE = re.compile(r"_(?:jpn|eng|jp|en)(?=$|[/.])", re.IGNORECASE)
OTHER_LANG_RE = re.compile(r"(?:^|/)(?:fre|ger|ita|spa|kor|cht|chs|cht2|chs2)/|_(?:fre|ger|ita|spa|kor|cht|chs)(?=$|[/.])", re.IGNORECASE)
_GUI_IDENT_RE = re.compile(rb"[A-Za-z_][A-Za-z0-9_]{3,}")

# Fallback resource type hashes only when checking names if magic is wrapped.
FONT_NAME_HINTS = ("font", "fnt", "gfd")


def _gui_base_name(entry_name: str) -> str:
    name = entry_name.replace("\\", "/").lower().split("/")[-1]
    if name.endswith(".gui"):
        name = name[:-4]
    return name


def extract_gui_strings(blob: bytes) -> set[str]:
    """Extract ASCII identifier strings from an MT Framework .gui binary."""
    return {
        m.decode("ascii")
        for m in _GUI_IDENT_RE.findall(blob)
        if not m.startswith(b"GUI")
    }


def should_skip_gui(name: str, gu_blob: bytes, jp_blob: bytes) -> Tuple[bool, List[str]]:
    """Return (skip, reasons) if MHGU's .gui should be preserved instead of replaced."""
    if _gui_base_name(name) in GUI_FORCE_INCLUDE:
        return False, []
    low = name.replace("\\", "/").lower()
    if any(s in low for s in SKIP_GUI_SUBSTRINGS):
        return True, ["skip_substring"]
    if _gui_base_name(name) in GUI_CONFIRMED_CRASH:
        return True, ["confirmed_crasher"]

    extra = sorted(extract_gui_strings(gu_blob) - extract_gui_strings(jp_blob))
    switch_hits = [
        s for s in extra if any(tok in s.lower() for tok in SWITCH_NODE_MARKERS)
    ]
    return bool(switch_hits), switch_hits


@dataclass
class ArcEntry:
    name: str
    type_hash: int
    csize: int
    size: int
    flags: int
    offset: int


class SimpleArc:
    """Minimal MT Framework v17 ARC reader/writer (fallback if mtarc.py is absent)."""

    def __init__(self, data: bytes) -> None:
        if data[:4] != ARC_MAGIC:
            raise ValueError("not an ARC archive")
        self.version, count = struct.unpack_from("<HH", data, 4)
        self.data = data
        self.entries: List[ArcEntry] = []
        for i in range(count):
            off = 12 + i * ARC_ENTRY_SIZE
            if off + ARC_ENTRY_SIZE > len(data):
                raise ValueError("truncated ARC entry table")
            name = data[off : off + 64].split(b"\0", 1)[0].decode("ascii", "replace")
            type_hash, csize, size_flags, data_off = struct.unpack_from("<IIII", data, off + 64)
            self.entries.append(
                ArcEntry(
                    name=name,
                    type_hash=type_hash,
                    csize=csize,
                    size=size_flags & SIZE_MASK,
                    flags=size_flags & ~SIZE_MASK,
                    offset=data_off,
                )
            )

    @classmethod
    def open(cls, path: Path) -> "SimpleArc":
        return cls(path.read_bytes())

    def read_entry(self, entry: ArcEntry) -> bytes:
        raw = self.data[entry.offset : entry.offset + entry.csize]
        if entry.csize == entry.size:
            try:
                return zlib.decompress(raw)
            except zlib.error:
                return raw
        return zlib.decompress(raw)

    def peek_magic(self, entry: ArcEntry) -> bytes:
        raw = self.data[entry.offset : entry.offset + entry.csize]
        if entry.csize == entry.size and raw[:4] in (GMD_MAGIC, GFD_MAGIC, GUI_MAGIC, TEX_MAGIC):
            return raw[:4]
        try:
            return zlib.decompressobj().decompress(raw, 4)
        except zlib.error:
            return raw[:4]

    @staticmethod
    def build(
        files: List[Tuple[str, int, bytes]],
        version: int = 17,
        flags: int = 0x40000000,
        align: int = 0x8000,
        level: int = 1,
    ) -> bytes:
        n = len(files)
        header = bytearray(ARC_MAGIC + struct.pack("<HHI", version, n, 0))
        table_end = 12 + n * ARC_ENTRY_SIZE
        data_start = ((table_end + align - 1) // align) * align if align else table_end
        off = data_start
        blobs: List[bytes] = []
        for name, type_hash, payload in files:
            comp = zlib.compress(payload, level)
            nb = name.encode("ascii", "replace")[:63]
            header += nb + b"\0" * (64 - len(nb))
            header += struct.pack("<IIII", type_hash, len(comp), (len(payload) & SIZE_MASK) | flags, off)
            blobs.append(comp)
            off += len(comp)
        if align:
            header += b"\0" * (data_start - len(header))
        return bytes(header) + b"".join(blobs)


def canonicalize_lang_key(path_str: str) -> str:
    """Normalize jpn/eng directory segments and _jpn/_eng suffixes for cross-region matching."""
    norm = path_str.replace("\\", "/").lower()
    norm = LANG_DIR_RE.sub(lambda m: m.group(1), norm)
    norm = LANG_SUFFIX_RE.sub("", norm)
    return norm


def is_other_eu_lang(path_str: str) -> bool:
    """Return True for non-English EU/localized entries (fre/ger/ita/spa/etc.) we should leave alone."""
    norm = path_str.replace("\\", "/").lower()
    return bool(OTHER_LANG_RE.search(norm))


def is_text_or_font(
    entry_name: str,
    payload: bytes,
    include_fonts: bool,
    include_gui: bool = True,
    type_hash: Optional[int] = None,
) -> Optional[str]:
    """Classify an archive entry as 'gmd', 'font', 'gui', 'gui_tex', or None."""
    magic = payload[:4]
    if magic == GMD_MAGIC:
        if type_hash is not None and type_hash != GMD_TYPE_HASH:
            return None
        return "gmd"
    lower = entry_name.replace("\\", "/").lower()
    if include_fonts:
        if magic == GFD_MAGIC:
            return "font"
        if any(hint in lower for hint in FONT_NAME_HINTS) and "button_" not in lower:
            return "font"
    if include_gui:
        if magic == GUI_MAGIC:
            return "gui"
        if magic == TEX_MAGIC and any(hint in lower for hint in GUI_TEX_HINTS):
            return "gui_tex"
    return None


def rewrite_gui_add_eng(data: bytes, prefix: bytes = b"eng\\") -> bytes:
    """Universally patch an MT Framework GUI\0 v2.15 binary to prefix internal GUI\\
    resource paths with eng\\ without shifting any existing offsets.

    Appends b"eng\\GUI\\...\0" strings to the end of the string table, repoints the
    exact u32 resource-table offsets inside [res_start, str_base), and updates file_size @ 0x08.
    """
    if len(data) < 0x120 or data[:4] != GUI_MAGIC:
        return data
    str_base = struct.unpack_from("<I", data, 0x104)[0]
    if not (0x120 < str_base < len(data)):
        # Fallback: locate the first header pointer into the tail string table.
        str_base = 0
        for off in range(0xC0, 0x120, 4):
            cand = struct.unpack_from("<I", data, off)[0]
            if 0x120 < cand < len(data) and data.find(b"GUI\\", cand) != -1:
                str_base = cand
                break
        if str_base == 0:
            return data

    # Resource table sits at [u32 @ 0xC8, u32 @ 0xFC) (verified on window_bg: [0x1a00, 0x1a50)).
    res_start = struct.unpack_from("<I", data, 0xC8)[0]
    res_end = struct.unpack_from("<I", data, 0xFC)[0]
    if not (0x120 <= res_start < res_end <= str_base):
        res_start = 0x120
        res_end = str_base

    # Find every null-terminated string in data[str_base:] that starts with b"GUI\".
    replacements: Dict[int, int] = {}
    buf = bytearray(data)
    pos = str_base
    orig_len = len(data)
    while pos < orig_len:
        end = data.find(b"\x00", pos)
        if end == -1:
            break
        s = data[pos:end]
        if s.startswith(b"GUI\\") and not s.startswith(prefix + b"GUI\\"):
            old_rel = pos - str_base
            new_rel = len(buf) - str_base
            buf.extend(prefix + s + b"\x00")
            replacements[old_rel] = new_rel
        pos = end + 1

    if not replacements:
        return data

    # Repoint matching u32 relative offsets in the Resource table [res_start, res_end).
    patched = 0
    for off in range(res_start, res_end - 3, 4):
        val = struct.unpack_from("<I", buf, off)[0]
        if val in replacements:
            struct.pack_into("<I", buf, off, replacements[val])
            patched += 1

    if patched == 0:
        return data

    # Keep 16-byte file alignment matching native MHGU .gui binaries, then update file_size @ 0x08.
    rem = len(buf) % 16
    if rem:
        buf.extend(b"\x00" * (16 - rem))
    struct.pack_into("<I", buf, 0x08, len(buf))
    return bytes(buf)


def find_extractor() -> Tuple[str, str]:
    """Locate bundled nstool/hactool next to this script first, then on PATH."""
    for tool in ("nstool", "hactool"):
        for cand in (_SCRIPT_DIR / tool, _SCRIPT_DIR / f"{tool}.exe"):
            if cand.is_file():
                return tool, str(cand)
        exe = shutil.which(tool)
        if exe:
            return tool, exe
    raise RuntimeError(
        "Neither 'nstool' nor 'hactool' was found on PATH.\n"
        "Install one of them, or extract the MHXX RomFS manually and pass --mhxx-romfs <dir>."
    )


def extract_nsp_romfs(nsp_path: Path, keys_path: Path, work_dir: Path, label: str) -> Path:
    """Extract the largest NCA's RomFS from an NSP using nstool or hactool."""
    if not nsp_path.is_file():
        raise FileNotFoundError(f"NSP not found: {nsp_path}")
    if not keys_path.is_file():
        raise FileNotFoundError(f"Keys file not found: {keys_path}")

    tool_name, tool_exe = find_extractor()
    nsp_path = nsp_path.resolve()
    keys_path = keys_path.resolve()
    work_dir = work_dir.resolve()
    pfs_dir = work_dir / f"{label}_pfs0"
    romfs_dir = work_dir / f"{label}_romfs"
    pfs_dir.mkdir(parents=True, exist_ok=True)
    romfs_dir.mkdir(parents=True, exist_ok=True)

    print(f"[extract] unpacking NSP container ({label}): {nsp_path.name} via {tool_name}")
    if tool_name == "nstool":
        cmd = [tool_exe, "-k", str(keys_path), "-x", "/", str(pfs_dir), str(nsp_path)]
    else:
        cmd = [tool_exe, "-k", str(keys_path), "-t", "pfs0", f"--pfs0dir={pfs_dir}", str(nsp_path)]
    keys_dir = keys_path.resolve().parent
    title_keys = keys_dir / "title.keys"
    if title_keys.is_file():
        print(f"[extract] using title.keys from {title_keys}")
    subprocess.run(cmd, check=True, cwd=str(keys_dir))

    ncas = sorted(pfs_dir.glob("*.nca"), key=lambda p: p.stat().st_size, reverse=True)
    if not ncas:
        raise RuntimeError(f"No .nca files found inside {nsp_path}")

    # Pick up any ES Ticket (.tik) inside the NSP for titlekey-encrypted eShop NCAs.
    tik_files = sorted(pfs_dir.glob("*.tik"))
    tik_arg_sets: List[List[str]] = [[]]
    if tool_name == "nstool" and tik_files:
        tik_data = tik_files[0].read_bytes()
        if len(tik_data) >= 0x2B0:
            rights_id = tik_data[0x2A0:0x2B0].hex()
            enc_titlekey = tik_data[0x180:0x190].hex()
            print(f"[extract] found ticket {tik_files[0].name} (rights_id={rights_id})")
            # Prefer without --titlekey for cartridge/standard NCAs, or with --titlekey for eShop NCAs.
            tik_arg_sets = [["--titlekey", enc_titlekey], []]

    def _find_extracted_romfs(root: Path) -> Optional[Path]:
        if (root / "nativeNX").is_dir():
            return root
        for child in root.iterdir():
            if child.is_dir() and (child / "nativeNX").is_dir():
                return child
        return None

    # nstool v1.9.2 mounts Program NCA partitions by numeric index (/0/ code, /1/ romfs, /2/ logo).
    # Also try named paths (/data/, /romfs/) as fallbacks for other nstool builds.
    nstool_vpaths = ["/1/", "/data/", "/romfs/"]

    # Try largest NCAs first (Program NCA holds RomFS); skip tiny meta/control NCAs.
    for nca in ncas:
        if nca.name.endswith(".cnmt.nca"):
            continue
        size_mb = nca.stat().st_size / (1024 ** 2)
        if label == "base" and size_mb < 100:
            continue
        print(f"[extract] trying NCA {nca.name} ({size_mb / 1024:.2f} GiB)")
        if tool_name == "nstool":
            for tik_args in tik_arg_sets:
                for vpath in nstool_vpaths:
                    cmd = [tool_exe, "-k", str(keys_path)] + tik_args + ["-x", vpath, str(romfs_dir), str(nca)]
                    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=str(keys_dir))
                    found = _find_extracted_romfs(romfs_dir)
                    if res.returncode == 0 and found is not None:
                        print(f"[extract] extracted RomFS from {nca.name} ({vpath}) -> {found}")
                        return found
                    err_txt = (res.stderr or res.stdout).decode("utf-8", "replace").strip()
                    if err_txt:
                        last_lines = "\n".join(err_txt.splitlines()[-4:])
                        print(f"[extract] {nca.name} ({vpath}) did not yield nativeNX (rc={res.returncode}):\n{last_lines}")
        else:
            cmd = [tool_exe, "-k", str(keys_path), "-t", "nca", f"--romfsdir={romfs_dir}", str(nca)]
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=str(keys_dir))
            found = _find_extracted_romfs(romfs_dir)
            if res.returncode == 0 and found is not None:
                print(f"[extract] extracted RomFS from {nca.name} -> {found}")
                return found
            err_txt = (res.stderr or res.stdout).decode("utf-8", "replace").strip()
            if err_txt:
                last_lines = "\n".join(err_txt.splitlines()[-6:])
                print(f"[extract] {nca.name} failed (rc={res.returncode}):\n{last_lines}")

    raise RuntimeError(f"Could not extract RomFS from any NCA inside {nsp_path}")


def overlay_tree(src: Path, dst: Path) -> None:
    """Copy files from src over dst (for applying a title update RomFS)."""
    for item in src.rglob("*"):
        rel = item.relative_to(src)
        target = dst / rel
        if item.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(item, target)


def _is_eng_path(rel: str) -> bool:
    low = rel.replace("\\", "/").lower()
    return bool(re.search(r"(^|/)eng?/|_(?:eng|en)(?=$|[/.])", low))


def index_arcs(native_nx: Path) -> Dict[str, List[Path]]:
    """Map canonical language-agnostic relative path -> all matching .arc paths.

    MHGU splits shared resources (like fonts in arc/resident.arc) and localized
    text (in eng/arc/resident_eng.arc) across separate archives that share the
    same canonical key as MHXX's single arc/resident.arc. Keeping all matching
    paths ensures both get patched instead of dropping the font archive.
    """
    mapping: Dict[str, List[Path]] = {}
    for arc_path in sorted(native_nx.rglob("*.arc")):
        rel = arc_path.relative_to(native_nx).as_posix()
        if is_other_eu_lang(rel):
            continue
        key = canonicalize_lang_key(rel)
        mapping.setdefault(key, []).append(arc_path)
    # Put English-specific archives last only for deterministic ordering; keep all.
    for paths in mapping.values():
        paths.sort(key=lambda ap: (1 if _is_eng_path(ap.relative_to(native_nx).as_posix()) else 0, str(ap)))
    return mapping


def index_loose_by_ext(native_nx: Path, extensions: Tuple[str, ...]) -> Dict[str, Dict[str, Path]]:
    """Scan native_nx once and return {ext: {canonical_key: Path}} for all requested extensions."""
    ext_set = {e.lower() for e in extensions}
    buckets: Dict[str, Dict[str, Path]] = {e: {} for e in ext_set}
    for fpath in sorted(native_nx.rglob("*")):
        if not fpath.is_file():
            continue
        ext = fpath.suffix.lower()
        if ext not in ext_set:
            continue
        rel = fpath.relative_to(native_nx).as_posix()
        if is_other_eu_lang(rel):
            continue
        buckets[ext][canonicalize_lang_key(rel)] = fpath
    return buckets


def index_loose_files(native_nx: Path, extensions: Tuple[str, ...]) -> Dict[str, Path]:
    """Map canonical language-agnostic relative path -> loose file path for given extensions."""
    mapping: Dict[str, Path] = {}
    ext_set = {e.lower() for e in extensions}
    for fpath in sorted(native_nx.rglob("*")):
        if not fpath.is_file() or fpath.suffix.lower() not in ext_set:
            continue
        rel = fpath.relative_to(native_nx).as_posix()
        if is_other_eu_lang(rel):
            continue
        mapping[canonicalize_lang_key(rel)] = fpath
    return mapping


@dataclass
class BuildStats:
    archives_scanned: int = 0
    archives_matched: int = 0
    archives_written: int = 0
    gmd_entries_copied: int = 0
    font_entries_copied: int = 0
    gui_entries_copied: int = 0
    gui_entries_skipped: int = 0
    gui_tex_entries_copied: int = 0
    loose_gmd_copied: int = 0
    loose_font_copied: int = 0
    loose_gui_copied: int = 0
    loose_gui_tex_copied: int = 0
    skipped_gui: List[str] = field(default_factory=list)
    unmatched_gu_gmd: List[str] = field(default_factory=list)
    output_arcs: List[str] = field(default_factory=list)


def build_japanese_mod(
    mhxx_romfs: Path,
    mhgu_romfs: Path,
    out_dir: Path,
    include_fonts: bool = True,
    include_gui: bool = True,
    dry_run: bool = False,
) -> BuildStats:
    mhxx_native = mhxx_romfs / "nativeNX" if (mhxx_romfs / "nativeNX").is_dir() else mhxx_romfs
    mhgu_native = mhgu_romfs / "nativeNX" if (mhgu_romfs / "nativeNX").is_dir() else mhgu_romfs

    if not mhxx_native.is_dir():
        raise FileNotFoundError(f"MHXX nativeNX directory not found: {mhxx_native}")
    if not mhgu_native.is_dir():
        raise FileNotFoundError(f"MHGU nativeNX directory not found: {mhgu_native}")

    stats = BuildStats()
    mhxx_arcs = index_arcs(mhxx_native)
    mhgu_arcs = index_arcs(mhgu_native)
    partial_root = out_dir / "romfs" / "nativeNX" / "partial" / "mhxx_jp"
    mhxx_arc_fonts: Dict[str, bytes] = {}
    mhxx_arc_gmd: Dict[str, Tuple[ArcEntry, bytes]] = {}
    seen_jp_font_arcs: set[Path] = set()
    # Pre-index loose files once so cross-archive GMD fallbacks (e.g. table/weapon00MsgData_jpn.gmd)
    # are available while building partial arcs.
    _loose_exts = (".gmd", ".gfd", ".tex", ".gui")
    mhxx_buckets = index_loose_by_ext(mhxx_native, _loose_exts)
    mhgu_buckets = index_loose_by_ext(mhgu_native, _loose_exts)
    mhxx_loose_gmd = mhxx_buckets[".gmd"]
    mhgu_loose_gmd = mhgu_buckets[".gmd"]
    # Track partial archives with unmatched real GMD entries for cross-archive fallback pass.
    pending_cross_arc_gmd: Dict[Path, Tuple[int, int, List[Tuple[str, int, bytes]], List[ArcEntry]]] = {}

    total_keys = len(mhgu_arcs)
    for idx, (key, gu_arc_paths) in enumerate(sorted(mhgu_arcs.items()), 1):
        if idx % 2000 == 0:
            print(f"[progress] {idx}/{total_keys} archive keys | wrote {stats.archives_written} partial arcs", flush=True)
        jp_arc_paths = mhxx_arcs.get(key)
        if not jp_arc_paths:
            stats.archives_scanned += len(gu_arc_paths)
            continue

        # Merge canonical lookup across all MHXX arcs sharing this key (usually 1).
        jp_entries: Dict[str, Tuple[ArcEntry, bytes]] = {}
        for jp_arc_path in jp_arc_paths:
            try:
                jp_arc = SimpleArc.open(jp_arc_path)
            except (OSError, ValueError, zlib.error):
                continue
            record_fonts = include_fonts and jp_arc_path not in seen_jp_font_arcs
            if record_fonts:
                seen_jp_font_arcs.add(jp_arc_path)
            # First peek all magics in this archive; if it contains any GUI\0 layout,
            # copy all matching TEX\0 entries in the same archive so no UI/background
            # texture referenced by a .gui blueprint is left behind.
            entry_magics = [(je, jp_arc.peek_magic(je)) for je in jp_arc.entries]
            arc_has_gui = False
            for je, magic in entry_magics:
                kind = is_text_or_font(je.name, magic, include_fonts=include_fonts, include_gui=include_gui, type_hash=je.type_hash)
                if kind is None and arc_has_gui and magic[:4] == TEX_MAGIC:
                    kind = "gui_tex"
                if kind is None:
                    continue
                try:
                    jdata = jp_arc.read_entry(je)
                except (OSError, zlib.error):
                    continue
                ek = canonicalize_lang_key(je.name)
                jp_entries[ek] = (je, jdata)
                if kind == "gmd" and je.type_hash == GMD_TYPE_HASH:
                    mhxx_arc_gmd[ek] = (je, jdata)
                if record_fonts and kind == "font":
                    mhxx_arc_fonts[ek] = jdata
                    if "." in ek:
                        mhxx_arc_fonts[ek.rsplit(".", 1)[0]] = jdata

        for gu_arc_path in gu_arc_paths:
            stats.archives_scanned += 1
            stats.archives_matched += 1
            # Even if jp_entries is empty, still scan gu_arc for real 0x242bb29a GMD entries
            # so cross-archive GMD fallback can fill them from other MHXX archives or loose .gmd files.

            try:
                gu_arc = SimpleArc.open(gu_arc_path)
            except (OSError, ValueError, zlib.error):
                continue

            out_entries: List[Tuple[str, int, bytes]] = []
            missed_gmd_entries: List[ArcEntry] = []
            rel_gu = gu_arc_path.relative_to(mhgu_native).as_posix()
            for ge in gu_arc.entries:
                if is_other_eu_lang(ge.name):
                    continue
                ekey = canonicalize_lang_key(ge.name)
                matched = jp_entries.get(ekey)
                if matched is None:
                    if ge.type_hash == GMD_TYPE_HASH and gu_arc.peek_magic(ge)[:4] == GMD_MAGIC:
                        missed_gmd_entries.append(ge)
                    elif gu_arc.peek_magic(ge)[:4] == GMD_MAGIC and ge.type_hash == GMD_TYPE_HASH:
                        stats.unmatched_gu_gmd.append(f"{rel_gu}::{ge.name}")
                    continue

                je, jdata = matched
                kind = is_text_or_font(ge.name, jdata, include_fonts=include_fonts, include_gui=include_gui, type_hash=ge.type_hash)
                if kind is None:
                    continue
                if kind == "gmd":
                    stats.gmd_entries_copied += 1
                elif kind == "font":
                    stats.font_entries_copied += 1
                elif kind == "gui":
                    try:
                        gu_data = gu_arc.read_entry(ge)
                    except (OSError, zlib.error):
                        stats.gui_entries_skipped += 1
                        stats.skipped_gui.append(f"{rel_gu}::{ge.name} [read_error]")
                        continue
                    skip, reasons = should_skip_gui(ge.name, gu_data, jdata)
                    if skip:
                        stats.gui_entries_skipped += 1
                        stats.skipped_gui.append(f"{rel_gu}::{ge.name} {reasons}")
                        print(f"[skip gui] {rel_gu}::{ge.name} -> {reasons}", flush=True)
                        continue
                    stats.gui_entries_copied += 1
                elif kind == "gui_tex":
                    stats.gui_tex_entries_copied += 1
                write_data = jdata
                if (
                    kind == "gui"
                    and ge.name.replace("\\", "/").lower().startswith("eng/")
                    and not je.name.replace("\\", "/").lower().startswith("eng/")
                ):
                    write_data = rewrite_gui_add_eng(jdata, b"eng\\")
                out_entries.append((ge.name, ge.type_hash, write_data))
                # MHXX .gui files store unprefixed paths (e.g. GUI\99_texture\...)
                # while MHGU entries have eng\ prefixed (eng\GUI\99_texture\...).
                # arcmerge.c natively appends extra entries, so also emit the JP
                # unprefixed name for fonts/UI textures when it differs from ge.name.
                if kind in ("font", "gui", "gui_tex") and je.name != ge.name:
                    out_entries.append((je.name, ge.type_hash, jdata))

            flags = gu_arc.entries[0].flags if gu_arc.entries else 0x40000000
            if missed_gmd_entries:
                pending_cross_arc_gmd[partial_root / rel_gu] = (
                    gu_arc.version,
                    flags,
                    list(out_entries),
                    missed_gmd_entries,
                )

            if not out_entries:
                continue

            seen_out = set()
            deduped = []
            for item in out_entries:
                k = (item[0], item[1])
                if k not in seen_out:
                    seen_out.add(k)
                    deduped.append(item)
            out_entries = deduped

            stats.archives_written += 1
            stats.output_arcs.append(rel_gu)

            if not dry_run:
                arc_bytes = SimpleArc.build(out_entries, version=gu_arc.version, flags=flags)
                dest = partial_root / rel_gu
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(arc_bytes)

    # Cross-archive GMD fallback pass: fill unmatched MHGU archive GMDs (like weapon00..14MsgData_eng
    # inside eng/arc/resident_eng.arc) from MHXX archives (e.g. arc/ui/equipMsgData.arc) or loose .gmd files.
    for dest_arc, (arc_ver, arc_flags, existing_entries, missed_list) in pending_cross_arc_gmd.items():
        rel_gu = dest_arc.relative_to(partial_root).as_posix()
        added = False
        out_entries = list(existing_entries)
        for ge in missed_list:
            ekey = canonicalize_lang_key(ge.name)
            jdata: Optional[bytes] = None
            arc_hit = mhxx_arc_gmd.get(ekey)
            if arc_hit is not None:
                jdata = arc_hit[1]
            else:
                lp = mhxx_loose_gmd.get(ekey) or mhxx_loose_gmd.get(f"{ekey}.gmd")
                if lp is not None:
                    try:
                        cand = lp.read_bytes()
                        if cand[:4] == GMD_MAGIC:
                            jdata = cand
                    except OSError:
                        jdata = None
            if jdata is None:
                stats.unmatched_gu_gmd.append(f"{rel_gu}::{ge.name}")
                continue
            out_entries.append((ge.name, ge.type_hash, jdata))
            stats.gmd_entries_copied += 1
            added = True
        if added:
            seen_out = set()
            deduped = []
            for item in out_entries:
                k = (item[0], item[1])
                if k not in seen_out:
                    seen_out.add(k)
                    deduped.append(item)
            if rel_gu not in stats.output_arcs:
                stats.archives_written += 1
                stats.output_arcs.append(rel_gu)
            if not dry_run:
                arc_bytes = SimpleArc.build(deduped, version=arc_ver, flags=arc_flags)
                dest_arc.parent.mkdir(parents=True, exist_ok=True)
                dest_arc.write_bytes(arc_bytes)

    # Loose .gmd message tables and .gfd fonts (most UI/menu/quest/dialogue text in MHGU lives here, not in .arc).
    loose_root = out_dir / "romfs" / "nativeNX"
    for key, gu_path in sorted(mhgu_loose_gmd.items()):
        jp_path = mhxx_loose_gmd.get(key)
        rel_gu = gu_path.relative_to(mhgu_native).as_posix()
        if jp_path is None:
            stats.unmatched_gu_gmd.append(rel_gu)
            continue
        stats.loose_gmd_copied += 1
        if not dry_run:
            dest = loose_root / rel_gu
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(jp_path, dest)

    if include_fonts:

        mhxx_loose_fonts = {**mhxx_buckets[".gfd"], **mhxx_buckets[".tex"]}
        mhgu_loose_fonts = {**mhgu_buckets[".gfd"], **mhgu_buckets[".tex"]}
        for key, gu_path in sorted(mhgu_loose_fonts.items()):
            rel_gu = gu_path.relative_to(mhgu_native).as_posix()
            low = rel_gu.lower()
            if gu_path.suffix.lower() == ".tex" and (
                not any(h in low for h in FONT_NAME_HINTS) or "button_" in low
            ):
                continue
            jp_path = mhxx_loose_fonts.get(key)
            if jp_path is not None:
                stats.loose_font_copied += 1
                if not dry_run:
                    dest = loose_root / rel_gu
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(jp_path, dest)
                continue
            # Fallback: extract matching font from MHXX .arc archives (e.g. resident.arc).
            key_no_ext = key.rsplit(".", 1)[0] if "." in key else key
            arc_data = mhxx_arc_fonts.get(key) or mhxx_arc_fonts.get(key_no_ext)
            if arc_data is not None:
                stats.loose_font_copied += 1
                if not dry_run:
                    dest = loose_root / rel_gu
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(arc_data)

    if include_gui:
        mhxx_loose_gui = mhxx_buckets[".gui"]
        mhgu_loose_gui = mhgu_buckets[".gui"]
        for key, gu_path in sorted(mhgu_loose_gui.items()):
            jp_path = mhxx_loose_gui.get(key)
            if jp_path is None:
                continue
            rel_gu = gu_path.relative_to(mhgu_native).as_posix()
            gu_data = gu_path.read_bytes()
            jp_data = jp_path.read_bytes()
            skip, reasons = should_skip_gui(rel_gu, gu_data, jp_data)
            if skip:
                stats.gui_entries_skipped += 1
                stats.skipped_gui.append(f"{rel_gu} {reasons}")
                print(f"[skip gui] {rel_gu} -> {reasons}", flush=True)
                continue
            stats.loose_gui_copied += 1
            if not dry_run:
                dest = loose_root / rel_gu
                dest.parent.mkdir(parents=True, exist_ok=True)
                if rel_gu.lower().startswith("eng/") and rel_gu.lower().endswith(".gui"):
                    dest.write_bytes(rewrite_gui_add_eng(jp_data, b"eng\\"))
                else:
                    shutil.copy2(jp_path, dest)
        mhxx_loose_ui_tex = mhxx_buckets[".tex"]
        mhgu_loose_ui_tex = mhgu_buckets[".tex"]
        for key, gu_path in sorted(mhgu_loose_ui_tex.items()):
            rel_gu = gu_path.relative_to(mhgu_native).as_posix()
            low = rel_gu.lower()
            if not any(hint in low for hint in GUI_TEX_HINTS):
                continue
            if any(h in low for h in FONT_NAME_HINTS) and "button_" not in low:
                continue
            jp_path = mhxx_loose_ui_tex.get(key)
            if jp_path is None:
                continue
            stats.loose_gui_tex_copied += 1
            if not dry_run:
                dest = loose_root / rel_gu
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(jp_path, dest)

    if not dry_run:
        out_dir.mkdir(parents=True, exist_ok=True)
        manifest = {
            "mod": out_dir.name,
            "partial_root": str(partial_root.relative_to(out_dir).as_posix()),
            "include_fonts": include_fonts,
            "include_gui": include_gui,
            "archives_scanned": stats.archives_scanned,
            "archives_matched": stats.archives_matched,
            "archives_written": stats.archives_written,
            "gmd_entries_copied": stats.gmd_entries_copied,
            "font_entries_copied": stats.font_entries_copied,
            "gui_entries_copied": stats.gui_entries_copied,
            "gui_entries_skipped": stats.gui_entries_skipped,
            "gui_tex_entries_copied": stats.gui_tex_entries_copied,
            "loose_gmd_copied": stats.loose_gmd_copied,
            "loose_font_copied": stats.loose_font_copied,
            "loose_gui_copied": stats.loose_gui_copied,
            "loose_gui_tex_copied": stats.loose_gui_tex_copied,
            "skipped_gui": stats.skipped_gui,
            "unmatched_gu_gmd_count": len(stats.unmatched_gu_gmd),
            "unmatched_gu_gmd": stats.unmatched_gu_gmd,
            "output_arcs": stats.output_arcs,
        }
        (out_dir / "manifest.json").write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    return stats


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Extract Japanese text (and fonts) from an MHXX NSP into an MHGURecomp partial-archive mod."
    )
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--nsp", type=Path, help="Path to base MHXX .nsp file")
    src.add_argument("--mhxx-romfs", type=Path, help="Path to an already-extracted MHXX romfs/ directory")

    p.add_argument("--update-nsp", type=Path, help="Optional MHXX title update .nsp (e.g. 1.4.0)")
    p.add_argument(
        "--keys",
        type=Path,
        default=Path.home() / ".switch" / "prod.keys",
        help="Path to Switch prod.keys (default: ~/.switch/prod.keys)",
    )
    p.add_argument("--mhgu-romfs", type=Path, required=True, help="Path to MHGURecomp/data/romfs")
    p.add_argument(
        "--out",
        type=Path,
        default=Path("mods") / "MHXX-Japanese",
        help="Output mod directory (default: mods/MHXX-Japanese)",
    )
    p.add_argument(
        "--no-fonts",
        action="store_true",
        help="Skip font resource extraction (only extract GMD text tables)",
    )
    p.add_argument(
        "--no-gui",
        action="store_true",
        help="Skip .gui dialog/window layouts and matching gui/ textures",
    )
    p.add_argument(
        "--work-dir",
        type=Path,
        help="Temporary directory for NSP extraction (deleted only if auto-created)",
    )
    p.add_argument(
        "--dry-run",
        action="store_true",
        help="Report matched/unmatched archives and entries without writing mod files",
    )
    return p.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    temp_ctx = None
    try:
        if args.mhxx_romfs is not None:
            mhxx_romfs = args.mhxx_romfs
        else:
            if args.work_dir is not None:
                work_dir = args.work_dir
                work_dir.mkdir(parents=True, exist_ok=True)
            else:
                tmp_parent = args.out.resolve().parent
                tmp_parent.mkdir(parents=True, exist_ok=True)
                temp_ctx = tempfile.TemporaryDirectory(prefix=".mhxx_jp_", dir=tmp_parent)
                work_dir = Path(temp_ctx.name)
            mhxx_romfs = extract_nsp_romfs(args.nsp, args.keys, work_dir, "base")
            if args.update_nsp is not None:
                update_romfs = extract_nsp_romfs(args.update_nsp, args.keys, work_dir, "update")
                print("[extract] overlaying update RomFS onto base RomFS")
                overlay_tree(update_romfs, mhxx_romfs)

        stats = build_japanese_mod(
            mhxx_romfs=mhxx_romfs,
            mhgu_romfs=args.mhgu_romfs,
            out_dir=args.out,
            include_fonts=not args.no_fonts,
            include_gui=not args.no_gui,
            dry_run=args.dry_run,
        )

        mode = "DRY RUN" if args.dry_run else "DONE"
        print(
            f"[{mode}] scanned {stats.archives_scanned} MHGU arcs | "
            f"matched {stats.archives_matched} | wrote {stats.archives_written} partial arcs | "
            f"{stats.gmd_entries_copied} arc GMD | {stats.loose_gmd_copied} loose GMD | "
            f"{stats.font_entries_copied} arc font | {stats.loose_font_copied} loose font | "
            f"{stats.gui_entries_copied} arc GUI | {stats.loose_gui_copied} loose GUI | "
            f"{stats.gui_entries_skipped} skipped GUI | "
            f"{stats.gui_tex_entries_copied} arc GUI tex | {stats.loose_gui_tex_copied} loose GUI tex | "
            f"{len(stats.unmatched_gu_gmd)} GU-only GMD fallbacks"
        )
        if not args.dry_run:
            print(f"[DONE] mod written to: {args.out}")
            print(f"[DONE] manifest written to: {args.out / 'manifest.json'}")
        return 0
    except Exception as exc:
        print(f"[ERROR] {exc}", file=sys.stderr)
        return 1
    finally:
        if temp_ctx is not None:
            temp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
