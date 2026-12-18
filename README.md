# Exact tensor ranks for polynomial multiplication over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

[Paper (PDF)](paper/paper.pdf) · [Manuscript](paper/paper.md) · [Proof guide](paper/guide.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json)

**How many scalar multiplications does a full polynomial product need?** Over a field with $q$ elements, take coefficient lists of lengths $a=m+1\le b=n+1$ and put $s=m+n$. A product of a linear form on each input costs one. All linear recombination is free. We require every output coefficient, allow unrelated input forms and compute ordinary tensor rank.

**AI disclosure.** OpenAI Codex contributed substantially to the results, proofs, software, Lean formalization and writing. [Contribution and review record](AI_USE.md). Independent human review remains open.

## A formula for whole families

For $q\ge4$, $a\ge q$ and $s\le3q+4$, the exact answer is

$$
R_q(a,b) = s+1+\left\lceil\frac{s-q}{2}\right\rceil.
$$

For the two shortest lengths $a=q$ and $a=q+1$ the formula holds through $s=q^2$, including over the two smallest fields. The [general theorem](paper/paper.md#1-main-results) states a lower bound without an upper limit on $s$ and a broader condition for equality. Lean proves both directions for arbitrary finite fields in [UBridge.lean](lean/eleven-bounds/UBridge.lean). The original release concerned eleven outputs. These general statements are new in v0.2.0.

**Example.** At lengths $9,9$ over $\mathbb F_4$, the $17$ output coefficients require **23** products. Each term yields a matrix measuring the difference between shifting one input and shifting the other. Together these matrices must span at least six dimensions beyond the output slices. Taking five rational evaluations and six quadratic remainders attains the bound. The [worked example](paper/guide.md#nine-by-nine-over-four-elements) follows both directions.

## Eleven output coefficients

| Field | 1 × 11 | 2 × 10 | 3 × 9 | 4 × 8 | 5 × 7 | 6 × 6 |
|---|---:|---:|---:|---:|---:|---:|
| F₂ | 11 | 15 | 17 | 17 | 18* | 17* |
| F₃ | 11 | 14 | 15 | 15 | 15 | 15 |

**Balancing can reduce binary rank.** The drop from eighteen to seventeen at fixed output length needs the first starred lower bound and only the upper formula for the square. Both starred lower bounds use exhaustive computations outside Lean. Lean proves all twelve upper bounds and the other ten exact ranks. [Table.lean](lean/eleven-bounds/Table.lean) states those ten results and isolates the two searches. The square cases close the intervals in [Wang, v11, Table 1](https://arxiv.org/pdf/2603.07280v11#page=4).

## Checking the arguments

Use Python 3.10 or later for the small checks.

* Run `python3 -B checks/quadratic.py` for the 36 four-element examples. It checks the constructions. The lower bound comes from the proof.
* Run `python3 -B checks/identity.py` for all twelve table identities and `python3 -B checks/hyperplanes.py` for the short hand calculations in Section 5.
* With the [pinned dependencies](VERIFY.md) installed, run `bash scripts/verify.sh shift` for the general theorem, `bash scripts/verify.sh table` to include the small ranks and reductions, or `bash scripts/verify.sh` for every Lean file.
* Run `bash scripts/exhaustive.sh` for the two starred lower bounds. The [verification notes](VERIFY.md) explain the second rectangular computation, the retained release programs and the limits of the logs.

Cite [v0.2.0](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/releases/tag/v0.2.0) using [the citation file](CITATION.cff). The [earlier preprint](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/releases/tag/v0.1.0) remains available. No priority claim is implied.
