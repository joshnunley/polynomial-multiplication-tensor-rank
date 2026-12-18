# Tensor rank of polynomial multiplication with eleven output coefficients over the two smallest fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Citation](CITATION.cff)

**Balancing inputs can reduce binary tensor rank.** Multiplying binary polynomials of lengths five and seven takes 18 products. At lengths six and six, 17 suffice and are necessary. The output length stays fixed.

| Field | 1 × 11 | 2 × 10 | 3 × 9 | 4 × 8 | 5 × 7 | 6 × 6 |
|---|---:|---:|---:|---:|---:|---:|
| F₂ | 11 | 15 | 17 | 17 | 18* | 17* |
| F₃ | 11 | 14 | 15 | 15 | 15 | 15 |

The two starred minima use native exhaustive lower bounds. All ten other minima are proved in Lean.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, software, Lean formalization, manuscript and review. [Contribution details and limitations](AI_USE.md). Independent human review is outstanding.

## What the result covers

Inputs are arbitrary polynomials with coefficient vectors of positive lengths $a,b$ and $a+b=12$. The output includes all eleven coefficients. The cost counts products of a linear form on each input, with free linear recombination. This is ordinary tensor rank over the stated field. There is no modulus, symmetry restriction or border limit.

The two square cases close the intervals reported in [Wang, version 11, Table 1](https://arxiv.org/pdf/2603.07280v11#page=4). For the explicit upper bounds see [the formulas](checks/eleven-products.json). Key `p,a` selects the field and first input length. Each triple stores the two forms and output vector as base-p integers, least significant digit first.

## How to check it

Lean proves all twelve upper bounds and ten exact minima. The two binary lower bounds marked with a star rely on the coverage arguments in Sections 6 through 8 and executable finite searches. The Lean equivalence in Table.lean isolates both remaining exclusions. Neither exclusion is a Lean theorem.

* [`ElevenTable.ten`, `ElevenTable.boundary`](lean/eleven-bounds/Table.lean)
* [`FiveSeven.boundary`](lean/FiveSeven.lean)
* [`Six.square_boundary`](lean/eleven-bounds/SBridge.lean)
* [`ElevenBound.binary_four`](lean/eleven-bounds/EFour.lean)
* [`Pencil.ternary_three`](lean/eleven-bounds/TThree.lean)
* [`Disp.ternary_four`, `Disp.ternary_five`, `Disp.ternary_six`](lean/eleven-bounds/DTernary.lean)

### Native computations

Run `python3 -B checks/identity.py` for the twelve upper identities. Run `bash scripts/exhaustive.sh` for all identities and both lower bounds, including the second hyperplane computation. Use a 64-bit host with Python 3.10 or later, Bash and an optimizing C++17 compiler on the path as `c++`. Allow several minutes and ample memory. The script builds temporary executables. The [recorded run](evidence/exhaustive.log) gives the counts. Timings vary.

The full run regenerates the [7,007 keys](checks/five-seven-cuts.txt) and compares them byte for byte. A fast replay with `python3 -B checks/audit_hyperplane.py --lifts-only` checks the listed spaces but cannot check the completeness of the list.

[Rebuild instructions](VERIFY.md) cover dependencies, commands and the [recorded Lean run](evidence/lean.log). Cite the [versioned preprint](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.1.0/paper/paper.pdf) and give the tag or commit when referring to proof code. The repository is a public research draft. No priority claim is implied.
