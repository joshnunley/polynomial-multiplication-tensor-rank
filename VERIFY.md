# Rebuilding the evidence

Lean proves both parts of the shift theorem over arbitrary finite fields, all twelve upper bounds and ten exact minima in the eleven-output table. The two binary lower bounds at lengths 5 by 7 and 6 by 6 rely on the mathematical coverage arguments in Sections 6 and 7 and executable searches. The Lean equivalence in Table.lean isolates both remaining exclusions.

## Lean

Use Bash, Git, elan and a SHA-256 utility (`sha256sum` or `shasum`). The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Allow several GB for the Mathlib cache. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The last command runs everything. To focus on one result, use one of the first two commands in the table in its place.

| Command | Local Lean modules | Printed reports | Last check |
|---|---:|---:|---|
| `bash scripts/verify.sh shift` | 17 | 51 | General theorem, including the equivalence to the all-input definition |
| `bash scripts/verify.sh table` | 56 | 167 | General theorem, ten exact small minima and two finite reductions |
| `bash scripts/verify.sh` | 125 | 311 | Also the supplementary square checks, search lemmas and original proof routes |

The script compares proof sources with [their hashes](evidence/lean.sha256), then compiles in dependency order in a fresh temporary directory. It checks compiler diagnostics and reviews the printed axiom reports against a short list of standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The entry point is [check.sh](lean/eleven-bounds/check.sh). A plain `lake build` does not run these checks.

The [v0.2.0 replay log](evidence/lean.log) records the checker run with the pinned Lean compiler and an existing matching Mathlib installation. Paths and build times may differ. Review especially the theorem types and definitions linked from the [README](README.md). The logs alone are insufficient to validate a proof.

The reduced checks use the same modules and order as the corresponding prefixes of the full run. The [proof guide](paper/guide.md) maps the statements to the individual files. The orbit argument in Section 5 is a shorter hand proof. Lean checks the corresponding exclusions individually. The distinction does not affect the formal status of the minimum.

## Small calculations

Use Python 3.10 or later. No packages or downloads are needed for these commands.

```sh
python3 -B checks/quadratic.py
python3 -B checks/identity.py
python3 -B checks/hyperplanes.py
```

These check the [36 four-element constructions](evidence/quadratic.log), the twelve table identities and the [four-by-eight hand calculations](evidence/hyperplanes.log). The first two are checks of constructions. The proofs of optimality use additional arguments.

## Exhaustive computations

Use a 64-bit host with Bash, Python 3.10 or later and an optimizing C++17 compiler available as `c++`. Each script builds temporary executables. Allow several minutes and ample memory.

```sh
bash scripts/exhaustive.sh
bash scripts/exhaustive.sh --reference
```

The [default run](evidence/exhaustive.log) uses [flats.cpp](checks/flats.cpp) for two direct exclusions and three projected catalogues. Its pair index, buckets and input matrices are generated internally. On a direct instance a successful cover stops the program with a nonzero exit code. On the three cuts the expected outputs are positive catalogues.

The [reference run](evidence/reference.log) instead uses [audit_poly6.cpp](checks/audit_poly6.cpp), [audit_poly57.cpp](checks/audit_poly57.cpp) and [hyperplane_cover.cpp](checks/hyperplane_cover.cpp). The [original paper](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.1.0/paper/paper.md) explains those specialized coverage arguments.

Each full run checks the upper data and compares the [7,007 projected keys](checks/five-seven-cuts.txt) byte for byte. Both use [hyperplane_lifts.cpp](checks/hyperplane_lifts.cpp) to reconstruct the spaces, reject invalid input, test a positive control and examine all 1,206,541 bases. Expected counts of unused slots and successful lifts are both zero. Timing fields vary. For a quick partial replay use `python3 -B checks/audit_hyperplane.py --lifts-only`. That command cannot establish completeness of the supplied list.

## Typeset the paper

The [Markdown source](paper/paper.md) includes the bibliography and disclosure. The PDF additionally uses the author, title and running heads in [results.json](metadata/results.json). Use Python 3.11, Pandoc 3, and a full TeX Live installation with pdfLaTeX.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The typeset output can differ in font metrics, PDF metadata and line breaks across installations.
