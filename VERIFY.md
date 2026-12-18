# Rebuilding the evidence

Lean proves all twelve upper bounds and ten exact minima. The two binary lower bounds marked with a star rely on the coverage arguments in Sections 6 through 8 and executable finite searches. The Lean equivalence in Table.lean isolates both remaining exclusions. Neither exclusion is a Lean theorem.

## Lean

Use Bash, Git, elan and a SHA-256 utility (`sha256sum` or `shasum`). The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Allow several GB for the Mathlib cache. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The script compares proof sources with [their hashes](evidence/lean.sha256), then compiles in dependency order in a fresh temporary directory. It checks compiler diagnostics and reviews the printed axiom reports against a short list of standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The entry point is [check.sh](lean/eleven-bounds/check.sh). A plain `lake build` does not run these checks.

The [release log](evidence/lean.log) records the checker run with the pinned Lean compiler and an existing matching Mathlib installation. Paths and build times may differ. Review especially the theorem types and definitions linked from the [README](README.md). The logs alone are insufficient to validate a proof.

### Native computations

Run `python3 -B checks/identity.py` for the twelve upper identities. Run `bash scripts/exhaustive.sh` for all identities and both lower bounds, including the second hyperplane computation. Use a 64-bit host with Python 3.10 or later, Bash and an optimizing C++17 compiler on the path as `c++`. Allow several minutes and ample memory. The script builds temporary executables. The [recorded run](evidence/exhaustive.log) gives the counts. Timings vary.

The full run regenerates the [7,007 keys](checks/five-seven-cuts.txt) and compares them byte for byte. A fast replay with `python3 -B checks/audit_hyperplane.py --lifts-only` checks the listed spaces but cannot check the completeness of the list.

## Typeset the paper

The [Markdown source](paper/paper.md) includes the bibliography and disclosure. The PDF additionally uses the author, title and running heads in [results.json](metadata/results.json). Use Python 3.11, Pandoc 3, and a full TeX Live installation with pdfLaTeX.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The typeset output can differ in font metrics, PDF metadata and line breaks across installations.
