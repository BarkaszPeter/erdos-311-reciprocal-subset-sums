# JSP-000260: reciprocal subset-sum approximation

**Disproof of the positive exponential-rate conjecture.**

Research direction: BarkaszPeter. Proof development and Lean formalization: Astra.

Read the [mathematical proof](paper/reciprocal-gap.md) and its [verification record](VERIFICATION.md).

Write `delta(N)` for the minimum nonzero value of
`|1 - sum {1/n : n in A}|` over subsets of `{1,...,N}`.
The exact verified target here is the **negation** of the existence of
`c in (0,1)` with `-log(delta(N))/N -> c`.

- `Solution.lean`: `Erdos311.negationOfPin` is the exact negation. The same file
  also proves `Erdos311.noPositiveLimit`, which excludes every positive finite
  limit. The result does not identify a liminf.
- `StatementCheck.lean`: independently restates the public delta definition,
  checks definitional equality, and applies the solution to the exact statement.
  The final assertion is `StatementCheck.original_exact`. The open conjecture's
  placeholder declaration is not imported.
- `PublicSharp.lean`: source adapter for
  `Arithmetic.V.SharpForm.towerCondition_5` from the exact published Vojta project.
  No extra axiom or program-oracle result is used.

## Pins and provenance

- Lean 4.34.1, release commit
  `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, with the upstream
  dependency list in `provenance/upstream-lake-manifest.json`.
- Readable Alpöge–Anonymous–Claude Vojta sources from
  [Andrew Sutherland's repository](https://github.com/AndrewVSutherland/alpoge-anon-claude)
  at repository commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`,
  subdirectory `projects/06-vojta`, tree
  `8f75ef2b2a963aa16e3e219455b499b09801ba9b`.
  [Independent upstream verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/06-vojta/index.html).
  The public source manifest copied into `provenance/upstream-source.sha256`
  is the verifier's published 6,157-entry manifest. The exact upstream module
  is `src/P/VojtaSharpForm/GermDepthBounds/AdjoinRange.lean`.
- [FormalConjectures statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/311.lean)
  and the Conjectures.io source type SHA-256
  `abe6fdd0e3a7c30017ef0d318fa03fc47d6292023b2f55706483812dd7555e81`.
  The latter is a statement-type identity reference only, not a submission to it.

The public Vojta dependency is not our work; the reciprocal-approximation
deduction and its Lean formalization are separate from that upstream proof.
Astra credit is separate from the published dependency. A local check is not external acceptance. See `PROVENANCE.md`.

## Native Lake source build

On a reviewer machine, with an authorized network and exact toolchain:

    lake update
    lake exe cache get
    lake build StatementCheck

For a read-only source-byte audit, run this against the public project
directory in the checkout (requires Python 3.8+):

    python scripts/check_source.py PATH/TO/REPO/projects/06-vojta --public-git PATH/TO/REPO

Those commands are a reproduction recipe, not a claim that the thousands of
upstream source modules have been rebuilt privately. Confirm the upstream
checked-out project tree and dependency revisions before drawing conclusions;
verify the exact statement and its axiom report, not only exit status. MIT
separately built the upstream source and published verification receipts.

## Offline portable export replay

Use the [public MIT solution export](https://math.mit.edu/~drew/alpoge-anon-claude/exports/06-vojta/VojtaConjectureProved.solution.ndjson.zst)
and preinstalled Lean and Mathlib caches. Python 3.8+ is required on a
little-endian machine; decompression uses the `zstd` command, or the bundled
Git-for-Windows zstd library, or the uncompressed export. The archive is
roughly 576 MB compressed and 3.53 GB decompressed, and the replay needs
additional local disk and memory. The repository does not include that
archive, any generated proof object, or any private chat log.

    python scripts/verify.py --lean-bin PATH/TO/LEAN/bin --packages PATH/TO/.lake/packages --export PATH/TO/VojtaConjectureProved.solution.ndjson.zst

The driver validates the export hash, checks the exact Lean release, checks the
Mathlib dependency revisions against the manifest and Git metadata, extracts
only the sharp theorem's transitive proof terms, and submits all 59,630 needed
declarations to the Lean kernel at trust level zero. It compiles the unchanged
solution body and independently restated exact negation, and checks their
printed transitive axioms. The standard whitelist is only
`propext`, `Classical.choice`, and `Quot.sound`.

An explicit `--manifest-only-local-cache` option permits the existing private
cache extracted without Git metadata. It is not the fresh reviewer default,
and its use gets recorded. The extra `--attested-module PATH` mode is for the
existing private, hash-pinned replay product only; it checks the proof and
statement again but does not replay the public export. Neither mode is a
native source build. All outputs go under the excluded `.build/` directory.
See `VERIFICATION.md` for exactly what was completed.
