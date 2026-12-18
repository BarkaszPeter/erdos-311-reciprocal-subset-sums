#!/usr/bin/env python3
"""Read-only check of the public native source tree against MIT's manifest."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import subprocess

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM_TREE = "8f75ef2b2a963aa16e3e219455b499b09801ba9b"
UPSTREAM_COMMIT = "91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
UPSTREAM_MANIFEST_SHA = "a92f556dce3a18db5ef49b37dc83fcb2c097d7407429f1ee6563807208d03f5a"
THEOREM = "src/P/VojtaSharpForm/GermDepthBounds/AdjoinRange.lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="directory with the public project06 files")
parser.add_argument("--public-git", type=Path,
                    help="optional outer public repository checkout for commit/tree verification")
args = parser.parse_args()
project = args.project.resolve()
manifest_file = ROOT / "provenance/upstream-source.sha256"
raw = manifest_file.read_bytes()
if hashlib.sha256(raw).hexdigest() != UPSTREAM_MANIFEST_SHA:
    raise SystemExit("The published source manifest hash does not match")
entries = {}
for line in raw.decode("ascii").splitlines():
    digest, filename = line.split()
    rel = PurePosixPath(filename[2:] if filename.startswith("./") else filename)
    if rel.is_absolute() or ".." in rel.parts or rel in entries:
        raise SystemExit("Unrecognized or duplicate manifest entry")
    entries[rel] = digest
if len(entries) != 6157:
    raise SystemExit("Unexpected source manifest size")
for rel, expected in entries.items():
    path = project.joinpath(*rel.parts)
    try:
        path.resolve().relative_to(project)
    except ValueError:
        raise SystemExit(f"File outside project: {rel}")
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Native source hash mismatch: {rel}")
decl = project.joinpath(*THEOREM.split("/")).read_text(encoding="utf-8")
if "theorem towerCondition_5 : TowerCondition_5 :=" not in decl:
    raise SystemExit("Required public theorem declaration not found")
print("6157/6157 public source manifest entries verified.")
print(f"{THEOREM}: {entries[PurePosixPath(THEOREM)]}")
if args.public_git is not None:
    tree = subprocess.check_output(
        ["git", "-C", str(args.public_git), "rev-parse", f"{UPSTREAM_COMMIT}:projects/06-vojta"], text=True
    ).strip()
    if tree != UPSTREAM_TREE:
        raise SystemExit(f"Public Git tree does not match: {tree}")
    print(f"Pinned public Git tree: {tree}")