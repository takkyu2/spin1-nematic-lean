# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Finite certificates](Certificates.md) · [Module index](Modules.md) ·
[Build log](verification/verify.log) · [Comparator log](verification/compare.log) ·
[Checker timestamps](verification/checker.log) · [Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on the standalone
repository on 2026-12-23 UTC (`03:34:32` to `06:04:38` UTC) on an arm64 macOS
host. A single clean two-worker build and declaration audit
([`scripts/verify.sh`](../scripts/verify.sh)) was followed immediately by a
dual-kernel export comparison ([`scripts/compare.sh`](../scripts/compare.sh)),
with each Lean worker restricted to a single thread.

## Observed timings and resource usage

Elapsed wall times, CPU times, and maximum resident set sizes (RSS) were
recorded with `/usr/bin/time -l` (excluding one-time Mathlib cache retrieval).
Peak RSS reports a single-process high-water mark rather than the simultaneous
sum across concurrent workers or a Linux cgroup limit.

| Command | UTC window | Wall (s) | User (s) | Sys (s) | Peak RSS (bytes) | Exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [`VERIFY_JOBS=2 ./scripts/verify.sh`](verification/verify.log) | 03:34:32–04:13:48 | 2355.26 | 3456.77 | 467.62 | 5,931,204,608 | 0 |
| [`./scripts/compare.sh`](verification/compare.log) | 04:13:48–06:04:38 | 6650.01 | 8610.33 | 289.30 | 4,314,677,248 | 0 |
| Combined local verification | 03:34:32–06:04:38 | 9005.27 | 12067.10 | 756.92 | — | 0 |

Saved logs replace the absolute checkout path with `<project>` and strip
trailing spaces. Key timing breakdowns from the two runs:

* **Single-pass build (`scripts/verify.sh`).** All 281 project modules built
  cleanly from an empty output directory with up to 2 single-threaded workers
  and **zero warnings** across all 280 proof modules (only the 8 expected
  `declaration uses sorry` warnings at the 8 independent statement slots in
  `Challenge.lean`). Summing individual module wall times gives 4,584.5 s:
  301.7 s across the 32 `Data*` tables, 1,520.2 s across the 15 `Assemble*`
  row-reconstruction modules, and 1,565.2 s across the 32 `Check*` Gram
  residual modules, with [CheckTailPage3](../Nematic/CheckTailPage3.lean) as
  the longest single module at 210.0 s.
* **Dual-kernel comparison (`scripts/compare.sh`).** Fresh exports from the
  verified build measured 63,710,159 bytes for `Challenge.ndjson` and
  514,440,315 bytes for `Solution.ndjson`. According to the monotonic
  line-receipt timestamps in [checker.log](verification/checker.log):
  * `con-ron --jobs=2 --verified` accepted all **57,078 exported declarations**
    (including transitive Mathlib and Lean core dependencies, plus 30
    in-process `Lean.Syntax` records folded by `con-ron`) in approximately
    **3,284.38 s (54 min 44 s)** (`437.36 s` to `3721.74 s`).
  * Lean's default kernel accepted the same export in approximately
    **2,928.22 s (48 min 48 s)** (`3721.74 s` to `6649.96 s`), finishing with
    `Your solution is okay!`.

| Exported file | Bytes | SHA-256 |
| --- | ---: | --- |
| `Challenge.ndjson` | 63,710,159 | `4873bef63892b1507ab54dceef2679899514fe13cf8546fb1c4a92125797fb2a` |
| `Solution.ndjson` | 514,440,315 | `6ab28acdae8dacde506f6be7857ecef6d8b2c09b21144163e60d701b633f125b` |

These export hashes identify the exact `.ndjson` files checked locally;
independent verification on another host or build layout does not require
identical serialized bytes.

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) validates the pinned Lean
   toolchain and Mathlib revision, clean Git checkouts of all nine packages in
   `lake-manifest.json`, canonical Apache-2.0 `LICENSE` text, consistency of
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff), exactness of
   [`comparator.json`](../comparator.json), repository and file size limits,
   `module` headers, prohibited tokens (`sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe`, `partial`, `implemented_by`, etc.) outside the
   eight intentional placeholders in `Challenge.lean`, verbatim agreement
   between the model sections of `Challenge.lean` and `Nematic/Model.lean`,
   acyclicity of the import graph, reachability of every proof module, and
   absence of `Challenge` from the transitive import closure of `Solution`.
2. **Single clean build.**
   `scripts/verify.sh` strips `.lake/build/lib/lean` from `LEAN_PATH`, verifies
   that no dependency root contains project artifacts, creates a fresh
   `.lake/verify-*/lib` directory, and builds all 281 project modules once in
   topological order (longest chain: 83 modules; at most two concurrent
   `lean -j1 -s32768 -DElab.async=false` workers, never scheduling two
   `Assemble*` jobs simultaneously). Any error or unexpected warning aborts
   the run.
3. **Axiom audit and independent restatement.**
   `scripts/verify.sh` checks [Axioms.lean](../Axioms.lean) in parallel with a
   generated `Restated.lean` that re-elaborates all model definitions and eight
   theorem statements from `Challenge.lean` in a fresh namespace `Restated`
   (sharing the single inductive type `Box` and proving `remote` agreement by
   list induction) and proves each via `Solution.lean`. All 8 public targets
   and all 8 restated targets depend exclusively on
   `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same immutable Mathlib
   import state and traverses every local kernel declaration. It audited all
   **13,060 local kernel declarations** in `Solution` (including 10,854
   theorems and 2,082 definitions, alongside 23 compiler-generated recursive
   implementations whose total kernel parents were verified with zero logical
   dependency on `_unsafe_rec`) and all **97 non-placeholder declarations** in
   `Challenge` (including 11 theorems and 83 definitions, alongside 1 recursive
   implementation), checking exact model, type, and axiom agreement via
   `Lake.Check.compareAt` and `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks every input file digest
   and every compiled artifact digest against the record written by
   `scripts/verify.sh`, exports `Challenge.ndjson` and `Solution.ndjson` via
   `leanexport` using Lake 4.36.0's exact target list, validates that the
   committed `comparator.json` omits `external_kernels`, writes a temporary
   configuration enabling only `con-ron --jobs=2 --verified`, and invokes
   `lake comparator` so that both `con-ron` and Lean's default kernel accept
   all eight targets. The temporary configuration is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `lean-sha256` (283 Lean files) | `1abab0a37d60b0a0bb3f369807c2d7d6e08172a51035e478ef04e8832bc946d3` |
| `inputs-sha256` (294 verification inputs) | `7c5d4904541ece07ad6b6bb1f1ad639c37744db0d77ad476badd03ab44064c73` |
| `artifact-sha256` (clean build outputs) | `aa8ed37345840a85d518b3c4a23eab3231ef086601e64e2689942488d41cce7a` |
| Lean source inventory | 283 files, 67,129 physical lines, 112,464,073 bytes; all start with `module`; longest file [DataTailPage3.lean](../Nematic/DataTailPage3.lean) (1,894 lines) |
| `Challenge.lean` | 299 physical lines, 13,821 bytes; sole import `public import Mathlib` |

The manifest [docs/verification/sources.sha256](verification/sources.sha256)
lists the 294 verification inputs: all 283 Lean files plus the 11 support files
(`.github/workflows/palomar-preflight.yml`, `CITATION.cff`, `LICENSE`,
`comparator.json`, `formalization.yaml`, `lake-manifest.json`, `lakefile.toml`,
`lean-toolchain`, `scripts/check.py`, `scripts/compare.sh`, and
`scripts/verify.sh`). Documentation, logs, and the optional candidate
regenerator `scripts/pages.py` are excluded from `inputs-sha256` so updating
documentation records does not alter the verified source fingerprint. Every
integer coefficient used in the proofs resides inside the hashed Lean files.

The complete standalone repository occupies **306 files and 112,680,079 bytes
(107.46 MiB)** (exact byte count verified by `python3 -B scripts/check.py --manifest`),
well below Palomar's 500 MiB public-checkout limit. Across the 32 Gram parity
pages, Lean certifies 6,108,688 action entries (3,059,816 lower-triangular
pairs with symmetry checked in the same kernel predicate) partitioned into
1,576 sub-blocks of at most 48 rows per side, together with 1,106 batched
parity-row reconstructions across 15 assembly modules covering all 1,820 orbit
representatives.

The initial commit also carries a `Source-Manifest-SHA256` trailer recording
the raw byte-for-byte digest of all release files outside `.git` and `.lake`.
On a clean checkout, the commands below print the recorded trailer and
recompute it:

```sh
git log --max-parents=0 --format='%(trailers:key=Source-Manifest-SHA256,valueonly)'
python3 -B - <<'PY'
import sys
sys.path.insert(0, "scripts")
import check
print(check.digest(check.manifest(check.release_files())))
PY
```

## Reproducing the verification

Start from a clean checkout of this repository with Git, Bash, `elan`, and
Python 3.10 or newer installed, and run all commands from the repository root.
The offline manifest check requires only the Python standard library.

```sh
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 /usr/bin/time -l ./scripts/verify.sh
/usr/bin/time -l ./scripts/compare.sh
```

On Linux, omit `/usr/bin/time -l` (or use `/usr/bin/time -v`). Run
`scripts/compare.sh` in the same checkout directory right after
`scripts/verify.sh` without modifying sources or moving `.lake/`.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/7bed2344ec58b90a2dd1e6afc738daaee4c937f5)
at commit `7bed2344ec58b90a2dd1e6afc738daaee4c937f5`, we ran its
[metadata validator](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/submission_contract.py),
[source inspector](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/source_requirements.py),
and
[comparator and manifest checks](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/scripts/verify_submission.py)
locally against this standalone repository. As recorded in
[docs/verification/registry.log](verification/registry.log), all static checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID checksum
extraction, arXiv and MSC2020 classifications, 8 targets with 3 permitted
axioms and no `external_kernels`, verbatim official Apache-2.0 `LICENSE`
matching `CITATION.cff` and `formalization.yaml`, 9 pinned packages, and 283
`module` Lean files with `Challenge.lean` importing only `Mathlib` within both
the 1,000-line / 100 KiB hard cap and the 300-line / 32 KiB preferred bound.

<details>
<summary>Reproducing the PalomarSubmission static check</summary>

Set `PALOMAR` to a local checkout of `PalomarRegistry/PalomarSubmission` at
commit `7bed2344ec58b90a2dd1e6afc738daaee4c937f5` with Python 3.11+ and PyYAML
installed, and run from the repository root:

```sh
python3 -B - <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path

root = Path.cwd()
pal = Path(os.environ["PALOMAR"]).resolve()
sys.path.insert(0, str(pal))
import yaml
from scripts import submission_contract as sc, source_requirements as sr, verify_submission as vs

rev = subprocess.check_output(["git", "-C", str(pal), "rev-parse", "HEAD"], text=True).strip()
assert rev == "7bed2344ec58b90a2dd1e6afc738daaee4c937f5"
assert vs.ROOT == pal
print("PalomarSubmission", rev, "PyYAML", yaml.__version__)
m = sc.load_formalization_metadata(root / "formalization.yaml")
p = sc.normalized_provenance(m)
print(m["version"], p["result_origin"], p["repository_role"], m["classification"])
assert p["result_origin"] == "original"
assert sc.declared_orcids(m, p) == ["0009-0002-7439-7066"]
c = vs.load_comparator_config(root / "comparator.json")
assert c["theorem_names"] == m["alignment"]["targets"] and "external_kernels" not in c
print(len(c["theorem_names"]), "targets and", len(c["permitted_axioms"]), "axioms")
lic = vs.repository_license_file(root)
cff = yaml.safe_load((root / "CITATION.cff").read_text())
assert lic.name == "LICENSE" and cff["license"] == m["project"]["license"] == "Apache-2.0"
print(lic.name, hashlib.sha256(lic.read_bytes()).hexdigest())
t = (root / "lean-toolchain").read_text().strip()
rc = json.loads((pal / "checker-revisions.json").read_text())["checkers"][t]
print("Lean", vs.supported_toolchain(t), "Registry con-ron", rc["release_tag"])
deps = vs.manifest_packages(root)
mathlib, = [d for d in deps if d["name"] == "mathlib"]
assert vs.allowed_roots()[1][mathlib["repository"].lower()]["include_semver_release_tags"]
print(len(deps), "pinned packages", mathlib["repository"], mathlib["revision"])
e, issues = sr.inspect_lean_sources(root)
assert not issues, issues
files = sr.lean_source_files(root)
rows = json.loads(subprocess.check_output(["lean", "-j1", "--deps-json", *files]))["imports"]
headers = {f: vs.parse_lean_header(json.dumps({"imports": [row]}))
           for f, row in zip(files, rows, strict=True)}
assert all(h.is_module for h in headers.values())
q = root / "Challenge.lean"
assert headers[q].imports == ("Mathlib",)
assert q.stat().st_size <= vs.MAX_CHALLENGE_BYTES
assert sr.physical_lines(q.read_text()) <= vs.MAX_CHALLENGE_LINES
print(e["files_checked"], "Lean modules. Challenge imports", *headers[q].imports)
print("Static checks passed.")
PY
```

</details>

## Platform differences and limitations

On Linux, Lake Comparator isolates execution with `bubblewrap` and unprivileged
user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the entire export and
comparison process tree in macOS Seatbelt (`sandbox-exec`) with a fresh
temporary `HOME`, disabled network access, and writes restricted to the export
directory, temporary directory, and `/dev/null`, passing
`--inadvisably-no-sandbox` to Lake (which prints the `WARNING: Sandbox disabled`
line in [compare.log](verification/compare.log)). Local scripts should only be
run on trusted checkouts.

The pinned Palomar
[checker table](https://github.com/PalomarRegistry/PalomarSubmission/blob/7bed2344ec58b90a2dd1e6afc738daaee4c937f5/checker-revisions.json)
pairs Lean 4.36.0 with a `con-ron` build tagged `v4.37.0-rc2`, whereas this
local run used the `con-ron` binary bundled with Lean 4.36.0. Hosted Linux
GitHub Actions execution (e.g., on `palomar-standard-v1` or
`palomar-namespace-16x32-v1`), live ORCID lookup, Verso HTML rendering, Palomar
Registry acceptance, and independent peer review are outside the scope of this
local verification record.
