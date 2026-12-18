# Reading the polynomial product proofs

[Paper](paper.pdf) · [Text](paper.md) · [Build instructions](../VERIFY.md) · [AI contribution](../AI_USE.md)

## Nine by nine over four elements

Think of a bilinear formula as a list of rank-one matrices. For coefficient $j$ of the product, the matrix has ones on the $j$th antidiagonal and zeros elsewhere. To compute all $17$ coefficients the span of the list must contain all $17$ such matrices.

**Count what is left.** Subtract each entry of a matrix from its neighbor on the same antidiagonal. Every target matrix disappears. A rank-one term $u v^\top$ becomes a difference of two outer products, of rank at most two. If these differences span $k$ dimensions, the original list has at least $17+k$ terms.

Suppose $22$ terms suffice. Then $k\le5$. The polynomial $h=t^4-t$ vanishes on the field. The space $hP_{12}$ has dimension twelve. If the matrices in each independent group of terms miss even one row or column direction, Section 2 shows that a group spanning $d$ dimensions contributes rank at most $2d$ on this space. All groups together could recover at most ten dimensions.

Some group therefore fills both eight-dimensional spaces. The sum of the occupied dimensions would be sixteen. A connected group spanning $d\le5$ dimensions has sum at most $\max(3d-1,2d+2)\le14$. That is the contradiction.

**Build the matching formula.** Four finite values and the leading coefficient cost five products. Each of the six irreducible quadratics contributes two more coordinates at cost three. We have $5+12=17$ coordinates for $5+18=23$ products. Linear inversion recovers the whole product. The three products at a quadratic share a single shift direction. Thus the six extra products and six extra dimensions agree.

[quadratic.py](../checks/quadratic.py) encodes $a+b\omega$ as $a+2b$ with $\omega^2=\omega+1$. It builds the remainder forms, checks the multiplication identities on all monomial pairs and verifies the ranks of the output coordinates, scalar products and shift matrices. The [log](../evidence/quadratic.log) includes every unordered pair of lengths at least four with degree sum at most sixteen. The sample computations do not prove the minimum.

## Where the general theorem lives

[UBridge.lean](../lean/eleven-bounds/UBridge.lean) is the best starting point. The namespace is `ShiftSpace`. For $a=m+1,b=n+1$ the index pair in `allCosts K a b` is the pair of **lengths**. In `costs K m n` it is the pair of **degree bounds**. The field order is `Fintype.card K`. All divisions of natural numbers round down, so $(s-q+1)/2$ in Lean means $\lceil(s-q)/2\rceil$ here, for $s\ge q$.

| Question | Formal statement |
|---|---|
| Does the proof apply to arbitrary input forms? | `costs_eq` proves equivalence of the all-input [Scheme](../lean/ShortProducts.lean) and the [monomial table](../lean/eleven-bounds/DNeed.lean) in both directions. |
| What is unconditional for $q\le a\le b$? | `length_lower` proves the minimum-of-two lower bound for each attainable cost. |
| When does equality follow? | `lengths_capacity` assumes $s\le q^2$ and $c\le e$. The conclusion `IsLeast` includes the construction and rules out every smaller cost. |
| Which specializations are available? | `lengths_exact` gives the uniform range, `edge_exact` covers length $q$ and `wide_exact` the next length. `four_examples` specializes to field order four. |

### Following the argument

1. [DSlots](../lean/eleven-bounds/DSlots.lean) defines the difference of shifted products. [DNeed](../lean/eleven-bounds/DNeed.lean) proves `Formula.cost` by rank-nullity and computes the rank of the test on the full product.
2. At length $q$, [DEdge](../lean/eleven-bounds/DEdge.lean) tests all the generators once and those of rank at most one twice. `edge_killed` handles the possibility that $v(y)=0$ while $v(ty)\ne0$. Ignoring this case would miss the leading-coefficient term. This replaces the thirteen-pencil analysis at ternary lengths $3,9$.
3. For longer inputs [DBalance](../lean/eleven-bounds/DBalance.lean) turns an independent split into two linear functions of the product. [DResponse](../lean/eleven-bounds/DResponse.lean) and [DWindow](../lean/eleven-bounds/DWindow.lean) bound the rank of the restriction to multiples of $t^q-t$. [DAccount](../lean/eleven-bounds/DAccount.lean) descends to one component by induction on a finite set.
4. The reusable matrix argument is [DComponent](../lean/eleven-bounds/DComponent.lean), especially `component` and `joined_bound`. It needs neither a finite field nor a polynomial product. The paper follows a growing basis. Lean chooses a minimal set of outside generators whose span meets the old space and charges their rank using [DLink](../lean/eleven-bounds/DLink.lean) and [DCost](../lean/eleven-bounds/DCost.lean). [DSupport](../lean/eleven-bounds/DSupport.lean) applies the estimate. If a component contributes more than twice its width, both supports fill and the bound $2d+2$ is impossible because $q\ge2$.
5. [UQuad](../lean/eleven-bounds/UQuad.lean) counts available quadratics from unordered pairs of roots. [UPlaces](../lean/eleven-bounds/UPlaces.lean) proves linear recovery by divisibility. [UGather](../lean/eleven-bounds/UGather.lean) implements three scalar products per quadratic. [UExact](../lean/eleven-bounds/UExact.lean) counts and reindexes the products.

**Do not extrapolate the equality beyond its hypotheses.** Over the three-element field at degree sum ten, $c=4$ but there are only three monic irreducible quadratics. The lower bound is still fifteen for lengths $3,9$ through $6,6$. The [explicit lists](../lean/ElevenProducts.lean) supply the missing upper formulas. Conversely at binary lengths $6,6$ we have $c=4$, $e=4$, so the general lower bound is only fifteen. The computational section needs to exclude sixteen.

## The eleven-output table

Start at [Table.lean](../lean/eleven-bounds/Table.lean). `ElevenTable.Checked` lists ten exact statements and `ElevenTable.ten` proves them. `ElevenTable.All` adds the two starred cases. `ElevenTable.boundary` proves an equivalence with two finite exclusions. Equivalence alone leaves both exclusions open in Lean.

| Entries | Last steps |
|---|---|
| Both fields at lengths one and two, binary length three | [ExactShortProducts](../lean/ExactShortProducts.lean) uses injection, averaging and parity. |
| Ternary lengths three through six | [TThree](../lean/eleven-bounds/TThree.lean) and [DTernary](../lean/eleven-bounds/DTernary.lean) instantiate the general lower bounds and attach the constructions. |
| Binary lengths four and eight | [EFour](../lean/eleven-bounds/EFour.lean) uses the contradiction in [EDual](../lean/eleven-bounds/EDual.lean). |
| Binary lengths five and seven | [FiveSeven](../lean/FiveSeven.lean) proves equivalence with three possible hyperplane lifts. |
| Binary lengths six and six | [SBridge](../lean/eleven-bounds/SBridge.lean) proves equivalence with the sixteen-pair completion test. |

### Two ways to exclude a repeated form

Section 5 reduces fourteen forbidden masks to four orbits. At the last representative, $X_9=(1+t)(1+t+t^2)$ and $X_{13}=1+t^2+t^3$. A common multiple is $X_9X_{13}f$. Division by $X_3$ must give degree at most seven, so $\deg f\le2$. The three division maps, after factoring out $X_{13}$, have multipliers $1,1+t,1+t+t^2$. Subtracting consecutive maps shows why $tP$ and $t^2P$ must be killed. This is the six-in-five dimension argument. [hyperplanes.py](../checks/hyperplanes.py) checks the orbits, common multiples and the final coefficient calculations.

Lean instead proves the same exclusion for all fourteen masks directly. [ECopies](../lean/eleven-bounds/ECopies.lean) uses [EThin](../lean/eleven-bounds/EThin.lean), [ERecip](../lean/eleven-bounds/ERecip.lean) and [EClash](../lean/eleven-bounds/EClash.lean). The last file checks the incompatible inverse conditions one pair at a time. Both routes then use the dual vector at mask fifteen. Its quotient at slot thirteen has mask $8$, $16$ or $24$. The three corresponding products by $t$ fail divisibility by $1+t+t^2$.

### Reproducing the two computational lower bounds

One [program](../checks/flats.cpp) covers two direct exclusions and three projected catalogues. When reading the code distinguish the matrix, its class modulo the span of product matrices already in the target, and its defect modulo the entire target. Classes with identical defects can still give independent directions.

| Step | What to audit |
|---|---|
| `setup` | Form each target slice, eliminate it for the defect and separately eliminate the span of internal products for the class. Keep the smallest ID per class. The other IDs return during lifting. |
| `search` and `start` | Enumerate four distinct defects with equal pair sums, or one to four repeated defects with enough extra directions. The relevant counting statements are in [ProductSums](../lean/eleven-bounds/ProductSums.lean). |
| `extend` | Keep the first class in each outside coset. A necessary count of possible partners precedes elimination. All classes over that coset are used in the actual rank test. [ProductFlats](../lean/eleven-bounds/ProductFlats.lean) proves the dimension, averaging and difference lemmas. |
| `record` | A successful direct completion makes the run fail. For a projected completion record the cut and the five least greedy independent IDs. Compare the regenerated catalogue byte for byte. |
| [Lifting](../checks/hyperplane_lifts.cpp) | Reconstruct each projected space, including all product matrices within it. Test every basis for unused slots and rank-at-most-one residuals on the missing monomial. |

The 7,007 projected spaces and 1,206,541 bases are actual counts of distinct keys and of bases within the spaces. Earlier recursion counts in the logs count visits, which can repeat. The default rectangular proofs share the search implementation. The reference run uses the older, specialized coverage programs but shares the lifting program and much of the development history. Agreement helps catch errors and does not certify the C++ implementation in Lean.

## What became shorter

Measurements count local imports transitively, including the entry file. Physical lines include comments and blank lines. Different rows overlap.

| Scope | v0.1.0 | v0.2.0 |
|---|---:|---:|
| Main table proof | 73 files, 5,894 lines | 56 files, 5,349 lines |
| Longest chain of local imports to the table, counting the entry | 66 files | 34 files |
| Ending of the binary four-by-eight argument after EStrip and before EFour | 6 files, 428 lines | 2 files, 194 lines |
| C++ programs covering the two direct instances and three cuts, excluding lifting | 3 files, 771 lines | 1 file, 268 lines |
| All local Lean modules, including supplementary results | 105 files, 7,502 lines | 125 files, 9,569 lines |

The full tree grew because the new general theorem includes the interpolation proof and the older arguments are still checked. The original specialized endings are [EQuadratic](../lean/eleven-bounds/EQuadratic.lean), [TAlternative](../lean/eleven-bounds/TAlternative.lean) and [DAlternative](../lean/eleven-bounds/DAlternative.lean). The [v0.1.0 manuscript](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.1.0/paper/paper.md) describes those routes.
