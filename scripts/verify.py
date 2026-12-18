#!/usr/bin/env python3
"""Offline verification of the private proof using pinned installed Lean/Mathlib.

Use a public export and re-run its Lean kernel checks, or explicitly choose the
local mode that verifies with the pre-existing hash-attested replay module.
Only files in this repository's .build directory are created.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
EXPORT_SHA = "2ecb4aec37f2d15bef6bc0b1435eaba5e37f829d6d2cedbf82b7020ed5b3d97c"
EXPORT_ZST_SHA = "04fc753446f5421487be80b6a154cc7a8170744961b3444244a1be1f0ce6c866"
ATTESTED_SHA = "c8b3caad0e8a36e02e8d6375bc7afcab5478ee45ad4f2e15aa5b11ce81f6a801"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXE = ".exe" if os.name == "nt" else ""


def fail(message):
    raise SystemExit(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as fd:
        for chunk in iter(lambda: fd.read(2**20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, cwd, env, log):
    print("Running", cmd[0], log.name, flush=True)
    with log.open("wb") as fd:
        result = subprocess.run([str(x) for x in cmd], cwd=cwd, env=env,
                                stdout=fd, stderr=subprocess.STDOUT)
    content = log.read_text(encoding="utf-8-sig", errors="replace")
    if result.returncode or re.search(r"(?m)PANIC|\bsorryAx\b|declaration uses 'sorry'", content):
        print(content[-5000:], file=sys.stderr)
        fail(f"{log.name} failed (exit {result.returncode})")
    return content


def dependencies(packages, local):
    pinned = json.loads((ROOT / "provenance/upstream-lake-manifest.json").read_text())
    actual = json.loads((packages.parent.parent / "lake-manifest.json").read_text())
    amap = {p["name"]: p for p in actual["packages"]}
    paths = []
    for package in pinned["packages"]:
        name, revision = package["name"], package["rev"]
        if amap.get(name, {}).get("rev") != revision:
            fail(f"{name}: manifest does not declare the pinned revision")
        source = packages / name
        checkout = source / ".git"
        if checkout.exists():
            head = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
            if head != revision:
                fail(f"{name}: checkout does not match the pinned revision")
        elif not local:
            fail(f"{name}: no Git checkout; use an actual pinned cache or explicitly enable manifest-only local mode")
        destination = source / ".lake/build/lib/lean"
        if not destination.is_dir():
            if name == "Cli":
                # Lake infrastructure package; no Cli module is needed by
                # import Mathlib in the pinned proof replay.
                continue
            fail(f"{name}: compiled cache missing at {destination}")
        paths.append(destination)
    return paths


def dll_decompress(source, destination):
    # A fallback for bundled Git for Windows, whose zstd shared library is
    # already present even when no zstd command is installed.
    git = shutil.which("git.exe")
    if not git:
        fail("No zstd command or Git for Windows")
    dll = Path(git).resolve().parent.parent / "ucrt64/bin/libzstd.dll"
    if not dll.is_file():
        fail("Install the zstd CLI or pass the already decompressed public export")
    zstd = ctypes.CDLL(str(dll))
    size, ptr = ctypes.c_size_t, ctypes.c_void_p

    class Buffer(ctypes.Structure):
        _fields_ = [("buffer", ptr), ("size", size), ("position", size)]

    def func(name, result, *args):
        f = getattr(zstd, "ZSTD_" + name)
        f.restype, f.argtypes = result, args
        return f

    new = func("createDStream", ptr)
    init = func("initDStream", size, ptr)
    stream = func("decompressStream", size, ptr, ctypes.POINTER(Buffer), ctypes.POINTER(Buffer))
    iserror = func("isError", ctypes.c_uint, size)
    free = func("freeDStream", size, ptr)
    handle = new()
    if not handle:
        fail("Could not allocate zstd stream")
    memory = ctypes.create_string_buffer(2**21)
    try:
        remainder = init(handle)
        if iserror(remainder):
            fail("Could not initialize zstd stream")
        while data := source.read(2**21):
            incoming = Buffer(ctypes.cast(data, ptr), len(data), 0)
            while incoming.position < incoming.size:
                outgoing = Buffer(ctypes.addressof(memory), len(memory), 0)
                remainder = stream(handle, ctypes.byref(outgoing), ctypes.byref(incoming))
                if iserror(remainder):
                    fail("Error decompressing export")
                destination.write(memory.raw[:outgoing.position])
        if remainder:
            fail("Truncated public export")
    finally:
        free(handle)


def prepare_export(source, destination):
    if source.suffix == ".zst":
        if sha(source) != EXPORT_ZST_SHA:
            fail("Compressed public release SHA-256 mismatch; use the raw pinned export if recompressed")
        with destination.open("wb") as output:
            if zstd := shutil.which("zstd"):
                subprocess.run([zstd, "-d", "-c", "--", str(source)], stdout=output, check=True)
            elif os.name == "nt":
                with source.open("rb") as fd:
                    dll_decompress(fd, output)
            else:
                fail("Install the zstd CLI or provide the uncompressed export")
    else:
        shutil.copyfile(source, destination)
    if sha(destination) != EXPORT_SHA:
        fail("Uncompressed public release SHA-256 mismatch")
    (destination.parent / "solution.sha256").write_text(EXPORT_SHA, encoding="ascii")


def audit(text, expected, label):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    present = set()
    for name, entries in reports:
        known = {part.strip() for part in entries.split(",") if part.strip()}
        if not known <= STANDARD:
            fail(f"{label}: unexpected axioms for {name}: {known - STANDARD}")
        present.add(name)
    if not expected <= present:
        fail(f"{label}: missing reports for {expected - present}")
    return len(reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--packages", type=lambda s: Path(s).resolve(), required=True,
                        help="the .lake/packages directory of the pinned, built dependencies")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=lambda s: Path(s).resolve(), help="pinned MIT export (.ndjson or .ndjson.zst)")
    mode.add_argument("--attested-module", type=lambda s: Path(s).resolve(),
                      help="private reuse only; must match recorded SHA-256, does not replay the export")
    parser.add_argument("--manifest-only-local-cache", action="store_true",
                        help="allow the recorded local cache without checkout metadata; clearly label the receipt")
    args = parser.parse_args()
    if sys.byteorder != "little":
        fail("The public export index implementation requires little-endian arrays")
    build = ROOT / ".build"
    build.mkdir(exist_ok=True)
    if build.is_symlink() or build.resolve().parent != ROOT:
        fail("Build directory must be local to this repository")
    run = Path(tempfile.mkdtemp(prefix=("replay-" if args.export else "attested-"), dir=build))
    print("Isolated verification directory:", run, flush=True)
    deps = dependencies(args.packages, args.manifest_only_local_cache)
    lean = args.lean_bin / ("lean" + EXE)
    env = os.environ.copy()
    env["PATH"] = str(args.lean_bin) + os.pathsep + env.get("PATH", "")
    env["LEAN_SYSROOT"] = str(args.lean_bin.parent)
    env["LEAN_NUM_THREADS"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["LEAN_PATH"] = os.pathsep.join(map(str, deps))
    version = subprocess.check_output([str(lean), "--version"], env=env, text=True)
    if "version 4.34.1," not in version or LEAN_COMMIT not in version:
        fail("Exact Lean 4.34.1 release binary required")
    if args.export:
        runner = run / "kernel"
        runner.mkdir()
        (runner / "out").mkdir()
        for name in ("Inventory.lean", "ReplaySharp.lean", "indexproof.py", "sliceproof.py"):
            shutil.copyfile(ROOT / "scripts/kernel" / name, runner / name)
        prepare_export(args.export, runner / "solution.ndjson")
        checked([sys.executable, "-B", "indexproof.py"], runner, env, run / "index.log")
        checked([lean, "-j1", "Inventory.lean"], runner, env, run / "inventory.log")
        checked([sys.executable, "-B", "sliceproof.py"], runner, env, run / "slice.log")
        checked([lean, "-j1", "-c", "ReplaySharp.c", "ReplaySharp.lean"], runner, env, run / "replay-c.log")
        exe = runner / ("ReplaySharp" + EXE)
        checked([args.lean_bin / ("leanc" + EXE), "-O2", "-o", exe, "ReplaySharp.c"],
                runner, env, run / "replay-link.log")
        receipt = checked([exe], runner, env, run / "kernel-replay.log")
        if "Rechecking 59630 declarations with trust level 0" not in receipt or "Kernel accepted all 59630 declarations" not in receipt:
            fail("Expected public kernel replay receipt not found")
        upstream = runner / "out"
        evidence = "fresh public export dependency-slice replay"
    else:
        if args.attested_module.name != "ReciprocalVojtaSharp.olean" or sha(args.attested_module) != ATTESTED_SHA:
            fail("The attested module does not match the recorded file and digest")
        upstream = args.attested_module.parent
        evidence = "reuse of previously kernel-replayed local module; no fresh replay"
    (run / "PublicSharp.lean").write_text(
        "import ReciprocalVojtaSharp\n"
        "#check Arithmetic.V.SharpForm.towerCondition_5\n"
        "#print axioms Arithmetic.V.SharpForm.towerCondition_5\n", encoding="utf-8")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [run, upstream, *deps]))
    upstream_result = checked([lean, "-j1", "-o", "PublicSharp.olean", "PublicSharp.lean"],
                              run, env, run / "upstream.log")
    sol = checked([lean, "-j1", "-o", run / "Solution.olean", "Solution.lean"],
                  ROOT, env, run / "solution.log")
    statement = checked([lean, "-j1", "-o", run / "StatementCheck.olean", "StatementCheck.lean"],
                        ROOT, env, run / "statement.log")
    n = audit(upstream_result, {"Arithmetic.V.SharpForm.towerCondition_5"}, "upstream")
    n += audit(sol, {"PrivateReciprocal.verifiedRationalHeightBound",
                    "Erdos311.negationOfPin", "Erdos311.noPositiveLimit"}, "solution")
    n += audit(statement, {"StatementCheck.same", "StatementCheck.original_exact"}, "statement")
    summary = (
        f"{version.strip()}\n"
        f"Verification: {evidence}\n"
        f"Dependency metadata mode: {'manifest-only local allowed' if args.manifest_only_local_cache else 'Git HEAD checked'}\n"
        f"Public compressed archive sha256: {EXPORT_ZST_SHA}\n"
        f"Public uncompressed export sha256: {EXPORT_SHA}\n"
        f"Solution.lean sha256: {sha(ROOT / 'Solution.lean')}\n"
        f"StatementCheck.lean sha256: {sha(ROOT / 'StatementCheck.lean')}\n"
        f"{n} axiom reports passed; no nonstandard axioms.\n"
        "Exact assertion: StatementCheck.original_exact.\n"
    )
    (run / "SUMMARY.txt").write_text(summary, encoding="utf-8")
    print(summary, end="")


if __name__ == "__main__":
    main()