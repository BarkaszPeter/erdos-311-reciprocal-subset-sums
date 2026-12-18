# Lean verification record

- Verification date: 18 December 2026.
- Lean 4.34.1, release commit 5045d0056413266e57c625dcd7c365b10e377c52 (Windows).
- Mathlib: d13f23b723b8a846827a245b89c10fc7d3f11612.
- Exact target: StatementCheck.original_exact; proof entry: Erdos311.negationOfPin.
- Solution.lean SHA-256: 8309fd1012ad0c9a7f4ba1beb2b54cb3fb5182e7c2c3d0f1222865d2c018d5a7.
- StatementCheck.lean SHA-256: bebbf15831291959828827dd165ff21ecb3958f1c2e58153e1fca6fae86edfc8.

A fresh replay authenticated the public Vojta export and Lean's kernel
accepted all 59,630 needed declarations at trust level zero. The rebuilt
module then checked the disproof and the independently restated exact
statement. The driver exited 0; all 27 axiom reports contained only
propext, Classical.choice, and Quot.sound.

The local Windows installation used the pinned Mathlib cache in manifest-only
mode because its checkout metadata was unavailable. The readable source tree
was checked against the public manifest, but a full native build of that tree
was not completed in this project. The [README](README.md) provides the native
source recipe and the separate export-replay recipe. This is a local verification
record, not an external referee report or prize acceptance.

The Lean and Python files here are byte-for-byte the checked versions, including
the original review-stage comment in the main proof. Documentation was edited
for readability without changing the verification input hashes.
