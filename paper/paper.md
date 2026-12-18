# Tensor rank of polynomial multiplication with eleven output coefficients over the two smallest fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** We determine the bilinear rank of full polynomial multiplication over $\mathbb F_2$ and $\mathbb F_3$ for all twelve unordered choices of field and positive input lengths summing to twelve. The binary rank drops from eighteen at lengths five and seven to seventeen at six and six. A displacement argument proves the ternary lower bound for three splits at once. Ten minima and all upper bounds have Lean proofs. The remaining two binary minima use exhaustive computations, including an independent hyperplane check of the five-by-seven case.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematical reasoning, proof development, code, Lean formalization and writing. Fresh-context AI review is part of the release process. Independent human verification and peer review are outstanding. See [the contribution record](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.1.0/AI_USE.md).

## 1. Eleven output coefficients

Let $P_{a,b}(x,y)$ be the full polynomial product of coefficient vectors of lengths $a,b$. Its output at $k$ is $\sum_{i+j=k} x_i y_j$. Write $R_p(a,b)$ for the least number of products of a linear form in $x$ with a linear form in $y$ over $\mathbb F_p$, allowing free linear operations on inputs and outputs. The linear forms in the two factors may be unrelated. This measures ordinary tensor rank.

For **every positive split with $a+b=12$** the computation gives the following ranks. Exchanging the input factors preserves the rank.

| Lengths | $1,11$ | $2,10$ | $3,9$ | $4,8$ | $5,7$ | $6,6$ |
|:--|--:|--:|--:|--:|--:|--:|
| $\mathbb F_2$ | 11 | 15 | 17 | 17 | **18** | **17** |
| $\mathbb F_3$ | 11 | 14 | 15 | 15 | 15 | 15 |

In particular, balancing the inputs can **decrease** binary rank at fixed output length. The difference between $R_2(5,7)$ and $R_2(6,6)$ only requires the lower bound for the former and an upper formula for the latter.

[Wang, *Automated Lower Bounds for Bilinear Complexity over Finite Fields*, v11, Theorem 2 and Table 1](https://arxiv.org/pdf/2603.07280v11#page=4) gives the intervals $16\le R_2(6,6)\le17$ and $14\le R_3(6,6)\le15$. That table credits the upper bounds to Montgomery and to Barbulescu, Detrey, Estibals and Zimmermann respectively. Our purpose is to close the two gaps in that comparison. Priority for either lower bound is unestablished. The organization of the search by completing a space of matrices is related to [Covanov's work on optimal bilinear formulae](https://arxiv.org/abs/1705.07728).

The rank comparison is for full polynomial multiplication. In particular, the output is never reduced modulo a polynomial. Border rank, unrestricted multiplicative complexity, asymptotic cost and bit complexity are different problems. No priority claim is made.

**Proof structure.** Sections 2 through 5 account for the ten minima proved in Lean. Sections 6 and 7 give finite exclusions for the two remaining binary entries. The five-by-seven exclusion also has a separate proof by hyperplane restrictions in Section 8. The final section distinguishes the logical reductions from the computational evidence.

## 2. Formulas and elementary lower bounds

For key `"p,a"` in the formula file put $b=12-a$. Each triple $(u,v,w)$ represents vectors of lengths $a,b,11$ via base-$p$ digits in increasing order of significance. The algorithm is $\sum w(u^\top x)(v^\top y)$. The Python check expands this on all pairs of basis vectors, including every zero coefficient. In particular the unequal-input linear forms are given explicitly.

For each output coordinate $k$ the identity to check is
$$
\sum_{\ell=1}^r u_{\ell i}v_{\ell j}w_{\ell k}=[i+j=k]
$$
for every $0\le i<a$, $0\le j<b$. Bilinearity makes these coefficient tests sufficient for all inputs. The twelve formulas are supplied as explicit lists in `ElevenProducts.lean` and as data in `eleven-products.json`. The Lean proof checks the former and the accompanying Python program checks the latter.

There is also a short explanation of the upper bound of eighteen. Homogenize to degrees four and six. Evaluate at the three rational projective points, one quadratic place and both cubic places of the binary projective line. The finite moduli are $t,t+1,t^2+t+1,t^3+t+1,t^3+t^2+1$. They are pairwise coprime of total degree ten. A product of degree at most ten vanishing at infinity has degree at most nine, so these data determine it linearly. A product modulo an irreducible of degree $d$ uses at most $d(d+1)/2$ products. Use the $d$ diagonal terms and one product of sums for every pair of basis elements, then recover the two cross terms together by subtracting the diagonals. Total cost is $3+3+6+6=18$.

The short-input Lean proofs formalize all five lower bounds in this section. They quantify over unrestricted lists of linear forms on both factors and all output coefficients. The proof of injectivity uses the first nonzero coefficient of each factor. Active products define an injective map on the longer input, so there must be at least that many of them. In the binary three-coefficient case the sum of the first-input forms supplies an extra parity constraint.

**One short coefficient.** The eleven coordinate products are independent output slices. This gives the lower bound eleven.

**Two short coefficients.** Contract on any nonzero first argument. Multiplication by a nonzero polynomial is injective, so the resulting matrix has rank ten. Sum over the $p+1$ projective inputs. Each nonzero linear form contributes on exactly $p$ inputs, whence $pr\ge10(p+1)$. This gives fifteen and fourteen.

**Three short coefficients in characteristic two.** All seven nonzero contractions have rank nine. If $r\le16$, their weights, meaning numbers of surviving products, sum to at least 63 and at most $4r\le64$. The sum is divisible by four. Thus six weights are nine and one is ten. But the parity of the weight is a linear form, the sum of all first-input forms. On the seven nonzero vectors it is odd either zero or four times, never six. This proves $r\ge17$. 

## 3. Binary lengths four and eight

Suppose a binary formula used only sixteen products. The key observation is that a repeated input functional would force a whole three-dimensional space of contractions to be tight. We then use the behavior at zero, infinity and the irreducible quadratic. The Lean statement minimizes over arbitrary bilinear formulas.

Write $X_n,Y_n,Z_n$ for binary polynomials with coefficient mask $n$, taken at lengths $4,8,11$ respectively. Bit zero gives the constant coefficient. Write $[j]p$ for coefficient $j$ and $f_s$ for the binary dot product with mask $s$. Assume a formula of length 16, padding with zeros if necessary,
$$
       xy=\sum_i U_i(x)V_i(y)W_i.
$$
Both $U_i,V_i$ are linear, and $W_i$ has length eleven. The formula of length 17 gives the matching upper bound.

### 1. Two repeated directions and a local test

For nonzero $x$, let $S_x$ be the set of active indices $U_i(x)=1$. The map $y\mapsto xy$ is injective, so $|S_x|\ge8$. Call $x$ tight if equality holds. In that case the $V_i$ on $S_x$ are a basis of the dual. In particular, for each $i\in S_x$ there is a unique $y_i(x)$ with
$$
       x y_i(x)=W_i,\qquad V_j(y_i(x))=[i=j]\quad (j\in S_x).
$$

Suppose two terms vanish on the same hyperplane $H=\ker f_s$, $s\ne0$. Sum the active counts on its seven nonzero inputs. The lower bound is 56, and each of the other fourteen terms contributes at most four. Hence all seven are tight, and a third term cannot vanish on $H$.

For any four distinct nonzero inputs $D\subset H$ with sum zero, at least **two** terms are active on all four. Indeed the total is 32. Each available term contributes zero, two or four. With at most one contributing four the total would be at most 30. Call the two common outputs $w,z$. They must be independent. For every $x\in D$, $w/x$ and $z/x$ must be length-eight polynomials. Moreover the same two functionals $v,u$ must take values $(1,0)$ on every $w/x$ and $(0,1)$ on every $z/x$. See the common-term lemma.

Here are the small certificates excluding fourteen of the fifteen hyperplanes. In the middle column each tuple is $D$.

| Mask $s$ | Four inputs | Obstruction |
|---:|---|---|
| 1 | 4, 6, 12, 14 | reciprocal |
| 2 | 1, 5, 9, 13 | dimension 1 |
| 3 | 3, 7, 11, 15 | dimension 1 |
| 4 | 8, 9, 10, 11 | dimension 1 |
| 5 | 2, 7, 8, 13 | dimension 1 |
| 7 | 8, 11, 13, 14 | dimension 0 |
| 8 | 2, 3, 6, 7 | reciprocal |
| 9 | 9, 11, 13, 15 | dimension 0 |
| 10 | 1, 4, 11, 14 | dimension 1 |
| 11 | 3, 7, 9, 13 | incompatible inverses |
| 12 | 12, 13, 14, 15 | dimension 1 |
| 13 | 5, 7, 9, 11 | incompatible inverses |
| 14 | 1, 7, 11, 13 | dimension 0 |
| 15 | 5, 6, 10, 9 | reciprocal |

* **Dimension.** Intersect the four spaces $x\cdot \mathbb F_2[t]_{<8}$. Equivalently take multiples of the least common multiple of the four forms homogenized to degree three, of total degree ten. EThin gives linear equations forcing dimension at most one.
* **Reciprocal.** For the first three inputs $a,b,c$ in the row, $ab+ac+bc=0$. Then $w/a+w/b+w/c=0$, impossible on applying $v$. ERecip checks the identities coefficientwise.
* **Incompatible inverses.** The intersection has dimension three. For mask 11 it has basis $497,202,404$, and for mask 13 it has basis $801,490,980$. For each of the seven planes in the intersection choose a basis $w,z$. Form the eight vectors $w/x,z/x$ for $x\in D$. Among their linear relations, some relation uses an odd number from one of the two groups. Applying $v$ or $u$ contradicts this. EClash supplies one such relation for each ordered pair, including zero and dependent choices. The checker verifies both the parametrization and the divisions.

A zero first form would force every other first form to be zero or $f_6$, by applying the test to the zero term and any other. These cannot compute the product. Thus all sixteen first forms are nonzero. The only possible repetition is $f_6$, which occurs at most twice. This forces every form once and $f_6$ once more. Number the terms $1,\ldots,15$ by their masks, with the extra copy numbered $0$. EMaximum proves that such a numbering exists.

### 2. Two forced endpoint evaluations

In fact $V_1(y)=[0]y$ and $V_8(y)=[7]y$. To see why, take any output coefficient that is itself a product $f(x)g(y)$. If $W_i$ contributes to this coefficient we can replace the $i$th product by $fg$ in the formula. Express the old product as $fg$ plus all other products contributing to the coefficient, and substitute. The new length-16 formula still has the forced multiset of first forms. Hence $U_i=f$. Only term 1 can contribute to coefficient zero, and only term 8 to coefficient ten. This proves both identities without requiring any input symmetry. See the exchange lemma.

The tight inputs are $1,6,7,8,9,14,15$. At $x=6$ the active terms are $2,3,4,5,10,11,12,13$. Terms 11 and 13 are also active at $1,8,15$. Their possible nonzero output masks are $120,136,240$, by intersecting the four image spaces. Dividing by $X_6$ gives $20,60,40$. Thus the two corresponding preimages at $6$ form a basis of $\langle Y_{20},Y_{40}\rangle$. By the tight inverse identities, all six other active right forms vanish on this plane. See ESpecial and EEdge.

### 3. Read four coefficients near the two ends

Write $T_i=V_i(y)W_i$ and $R=T_0+T_6$. On a fixed right input the following identities hold in the indicated coefficients. In this table $x$ denotes a mask and $X_x y$ is the actual polynomial product.

| Left input | Coefficients 1 and 2 of $X_x y$ | Coefficients 9 and 8 of $X_x y$ |
|---:|---|---|
| 1 | $T_1+T_7+T_3+T_5$ | -- |
| 8 | -- | $T_8+T_{14}+T_{10}+T_{12}$ |
| 6 | $T_2+T_4+T_3+T_5$ | $T_2+T_4+T_{10}+T_{12}$ |
| 2 | $R+T_7+T_2+T_3$ | -- |
| 4 | -- | $R+T_{14}+T_4+T_{12}$ |

For the left column, omit any output active at $X_8=t^3$, since it is then divisible by $t^3$. On the right omit any active at $X_1=1$, since it then has degree at most seven. All remaining entries follow by reading the masks. EBands checks these six identities.

First use $y=Y_{20},Y_{40}$. Both have coefficients zero at the ends. Terms 1 and 8 therefore vanish. So do $2,3,4,5,10,12$ by part 2 above. Comparing the first and fourth rows and then the second and fifth gives
$$
\begin{array}{c|cccc}
y &[1]R &[2]R &[9]R &[8]R\\\hline
20&0&1&0&0\\
40&0&0&0&1
\end{array}
$$
The first row of the strip identities at $Y_{20}$ gives $[1]W_7=0,\ [2]W_7=1$. At the other end $[9]W_{14}=0,\ [8]W_{14}=1$ by the second row at $Y_{40}$. The readouts $[2],[8]$ show the two values of $R$ are independent. They span its entire image since $R$ uses only two terms. Hence $[1]R=[9]R=0$ for every right input.

Next take any $y$ with $y_0=y_7=0$, where $y_i=[i]y$. Using the first three rows of the strip identities gives
$$
     \bigl([1](T_2+T_4),[9](T_2+T_4)\bigr)=(y_1,y_6).
$$
These data run over the whole binary plane as $y$ varies. Thus the two-by-two readout matrix on $(V_2,V_4)$ is invertible, and $V_2,V_4$ both vanish when $y_0,y_1,y_6,y_7$ vanish. Also $[1]W_3=1$. Otherwise the fourth row would give $y_0=[1]T_2$ identically, forcing $V_2$ to vanish on all $y$ with $y_0=0$, contradicting the two independent readouts. The fifth row similarly gives $[9]W_{12}=1$.

Finally take $y=Y_{28},Y_{56}$. Then $y_0,y_1,y_6,y_7$ all vanish. We have $T_2=T_4=0$. Taking coefficients 1 and 9 of the last two rows forces $T_3=T_{12}=0$ as well. The third row gives $[2]T_5=[8]T_{10}=0$. The other rows now give
$$
      ([2]R,[8]R)=(y_2,y_5).
$$
Once more the two values of $R$ are independent. These are the inner coefficient and residual lemmas.

### 4. The quadratic contradiction

Put $q=t^2+t+1$. On multiplying by $X_2=t$, the term indices are $0,2,3,6,7,10,11,14,15$. Besides $0,6,11$ each is active at one of the tight inputs $7,9,14$, all divisible by $q$. Therefore
$$
                  ty\equiv R(y)+V_{11}(y)W_{11}\pmod q.
$$
Now $Y_{28}=t^2q$ and $Y_{56}=t^3q$. Their two residuals, which span the whole image of $R$, reduce into the line spanned by $W_{11}$ modulo $q$. This confines every $ty$ to that same line, impossible already for $y=1,t$.

EQuadratic uses the three nonzero functionals on this quotient. Their coefficient masks are $1755,877,1462$, given by the three nonzero period-three patterns with even parity. At least one kills $W_{11}$ and hence every residual, while being nonzero on $t$ or $t^2$. The final theorem includes padding and factor interchange. It is independent of the native searches.

## 4. Ternary lengths three and nine

For full polynomial multiplication of lengths three and nine over $\mathbb F_3$, a fourteen-product formula is impossible. The fifteen-product formula therefore attains the minimum.

We use homogeneous polynomials in two variables, with $P_j$ the space of forms of degree $j$. In coefficient computations we set one variable to one, so a length-three vector lies in $P_2$. Products of spaces denote spans of products. The identity to exclude is
$$
          xy=\sum_{\nu=1}^{14}U_\nu(x)V_\nu(y)W_\nu
          \quad(x\in P_2,\ y\in P_8).
$$
Here the left and right functionals are arbitrary. Zero terms are allowed.

### 1. One repeated direction forces a whole pencil

There are only thirteen projective linear forms on $P_2$. Some pair of terms vanish on a common two-dimensional subspace $A$ of $P_2$, also called a pencil. Its four projective members are represented by $x_0,x_1,x_2,x_3$.

At each $x_i$ at least nine terms survive, by injectivity on the right. Each of the other twelve terms is active at most three times. Thus all four active counts are nine. Precisely two terms vanish on $A$, and the other twelve split into four groups $G_i$ of three according to the unique $x_i$ where they vanish. Any three groups have their nine right functionals forming a basis of $P_8^*$. The corresponding output vectors are a basis of $x_i P_8$ when group $i$ is omitted.

For two distinct indices $i,j$, let $Y_{ij}$ be the common kernel of the six right forms in groups $i,j$. It has dimension three. For any triple of distinct indices $i,j,k$,
$$
              P_8=Y_{ij}\oplus Y_{ik}\oplus Y_{jk}.
$$
Indeed the three spaces are coordinate spaces in the corresponding basis. For four distinct indices $i,j,k,l$ we have
$$
          x_kY_{ij}=x_jY_{ik}=x_iY_{jk}=\langle W_\nu:\nu\in G_l\rangle.
$$
Each product is contained in the indicated three-space and has dimension three.

### 2. Growth forces a seventh output direction

Fix a pair $i,j$ and write $Y=Y_{ij}$. Multiplying the preceding equalities gives
$$
             x_i x_j P_8\ \subseteq\ P_4Y.
$$
For example $x_jY_{ik}=x_kY_{ij}$ handles the second summand of the direct sum. The third is analogous. Hence $\dim P_4Y\ge9$.

The successive increases of $d_n=\dim P_nY$ are nonincreasing. After dehomogenizing, write $E_n=P_nY$. Multiplication by $t$ maps $E_n/E_{n-1}$ onto $E_{n+1}/E_n$, since $E_{n+1}=E_n+tE_n$. With $d_0=3$ and $d_4\ge9$, integrality forces $d_2\ge7$. Indeed if $d_2\le6$ then the second increase is at most one, so $d_4\le8$.

If $A=hP_1$ for a linear $h$, cancel $h$ in the equalities in part 1 above. The same direct sum argument now gives $\dim P_2 Y\ge9$. But the two groups away from $i,j$ and the two exceptional terms provide at most eight vectors spanning $P_2Y$. Thus the pencil cannot have a common linear factor.

### 3. Two bad members of the pencil

The remaining pencils have no common root. Their four members partition the four rational points of the projective line according to where they vanish. At most two members can each have two distinct rational roots. Call a member bad if it has fewer than two distinct rational roots, so it is a square or irreducible. Choose two bad members $x_i,x_j$.

Take $c$ outside $A$. Let $E(y)$ be the contribution of the two exceptional terms at $c$. The rank of $E$ is at most two. For each bad member $x_s$, reduce outputs modulo $x_s$, writing $\pi_s$ for this projection. In coordinates this quotient has dimension two. Fix another member $x_r$.

The map $y\mapsto\pi_s(x_r y)$ is onto. There is a linear operator $M_s$ on the quotient such that $\pi_s(cy)=M_s\pi_s(x_r y)$. It is multiplication by $c/x_r$ modulo $x_s$. This is well defined since $x_r$ and $x_s$ are coprime. This operator is not scalar, since that would put $c$ in the span of $x_s,x_r$. It has at most one eigenline over the base field. Indeed the quotient algebra is a quadratic field or a ring of dual numbers. The finite linear checks can equally be performed with coefficient rows, including when one root is at infinity.

Every ordinary group except $G_s$ has outputs in $x_s P_8$. Consequently $\pi_s E$ factors through the three right forms of $G_s$, by subtracting the group's contribution at $c$ from $M_s$ times its contribution at $x_r$. This map is **nonzero**. Otherwise each projected output in $G_s$ would be zero or an eigenvector for $M_s$, by comparing the independent right forms one at a time. They cannot then span the two-dimensional quotient.

The nonzero maps $\pi_i E$ and $\pi_j E$ have independent row spaces since the two groups of right forms are independent together. The map $(\pi_i E,\pi_j E)$ has rank at least two, and $E$ has rank at most two. Thus $E$ vanishes on $Y_{ij}$. Both exceptional terms already vanish in combination on every left input from $A$, so on $P_2\times Y_{ij}$ the two other ordinary groups suffice. This forces $\dim P_2Y_{ij}\le6$, contradicting part 2 above.

### 4. Finite checks

The formal proof uses base-three coefficient masks, constant coefficient first. TIndex verifies a list of thirteen pencils directly against all left functionals. TLinear supplies the common factors in four cases. In each remaining pencil, the first two members of the ordered list are the bad ones and the third plays the role of $x_r$.

Each certificate gives $c$, two coefficient rows on the eleven outputs and a two-by-two matrix in row order. It checks annihilation, the multiplication identity on each input coordinate, that every eigenvector has first coordinate zero, and a nonzero first coordinate on some input at $x_r$. These are exactly the hypotheses used in TTest. The two certificates can choose different $c$ since both resulting relations are tested directly on the same two exceptional **input** coordinates. TSeparate and TTwo then show that those two input coordinates must vanish on the common kernel. No prior classification of the local algebras or externally computed search result is assumed.

## 5. A displacement argument for the other ternary splits

Consider the ordinary bilinear cost of full multiplication for input lengths $a,b$ with $4\le a\le b$ and $a+b=12$. The following single argument excludes fourteen products over $\mathbb F_3$. It uses linear algebra and the shift identity $(tx)y=x(ty)$. In particular the proof needs no classification of matrix spaces or search over projective planes.

### 1. A space of maps of rank at most two on the generators

Write $P_n$ here for polynomials of degree **less than** $n$. Suppose
$$
 xy=\sum_{j=1}^{14} u_j(x)v_j(y)w_j
 \qquad(x\in P_a,\ y\in P_b).
$$
The output vectors $w_j$ span $P_{11}$ since every monomial of degree at most ten occurs as a product. Consider the bilinear forms
$$
 D_j(x,y)= u_j(tx)v_j(y)-u_j(x)v_j(ty)
 \qquad(x\in P_{a-1},\ y\in P_{b-1}).
$$
Viewed as maps $P_{b-1}\to P_{a-1}^*$ they have rank at most two. Their span has dimension at most three since the eleven independent coefficient rows of the outputs are relations by the shift identity.

There is no nonzero common right kernel vector $y$. Otherwise every term with $v_j(y)\ne0$ satisfies $u_j(tx)=c_j u_j(x)$, with $c_j=v_j(ty)/v_j(y)$. Since $c_j^3=c_j$, that term kills $h=t^3-t$. Hence $hy=0$, a contradiction. Exchanging inputs proves that the images of the $D_j$ span $P_{a-1}^*$.

Thus $b-1\le6$, already impossible for $4$ by $8$. In the other two cases choose three basis maps $D,E,F$ among the generators. There must be three since $b-1\ge5$.

### 2. The generators split

Put $m=a-1$ and $n=b-1$. Thus $m+n=10$, $n\ge5$. The direct sum of the three image spaces has dimension at most six. Its summation map onto $P_m^*$ has kernel of dimension at most $6-m$. For nonzero scalars $\alpha,\beta,\gamma$, the map $y\mapsto(\alpha Dy,\beta Ey,\gamma Fy)$ is injective. Consequently $\alpha D+\beta E+\gamma F$ has rank at least $n-(6-m)=4$. No generator can use all three basis maps.

If a generator uses both $D$ and $E$, say $G=\alpha D+\beta E$, then
$$
  \dim(\operatorname{im} D\cap\operatorname{im} E)\ \ge n-4.
$$
Indeed on the common kernel of $G$ and $F$, of dimension at least $n-4$, $D$ is injective with image in this intersection. Two different pairs would therefore give two subspaces of dimension at least $n-4$ in the summation kernel, supported on the two pairs. These have zero intersection since the pairs share just one index. But $2(n-4)>6-m$. Thus at most one pair is used.

After reordering, every generator lies either in $\langle D\rangle$ or in $\langle E,F\rangle$. Split the terms of the formula accordingly, assigning zero maps to either side. Write $T_1,T_2$ for their contributions. Since the two spaces of maps are independent, the eleven shift relations hold separately on the two sides. In particular
$$
 T_i(tx,y)=T_i(x,ty).
$$

### 3. The split is impossible

Let $Y_1=\ker D$ and $Y_2=\ker E\cap\ker F$ inside $P_n$. Their dimensions are at least $n-2$ and $n-4$. Put $S_i=Y_i+tY_i\subset P_b$. Each gains at least one dimension, by shifting a polynomial of highest degree. For $y\in Y_i$, every term in group $i$ vanishes at $(h,y)$ and at $(h,ty)$. Indeed if $v_j(y)\ne0$ then $u_j(h)=0$ as before. If $v_j(y)=0$ but $v_j(ty)\ne0$ then $u_j$ vanishes on $P_{a-1}$, which contains $h$ since $a\ge5$.

Thus $T_i(h,S_i)=0$. A nonzero common element $z$ of $S_1,S_2$ would give $hz=0$. Hence the spaces are disjoint. Their dimensions sum to at least $2n-4$, exceeding $b=n+1$ for $n=6$. This excludes $5$ by $7$.

In the remaining case $n=5$, $a=b=6$, the spaces are complementary. The same argument works at $th$, since $th\in P_{a-1}$ and $u_j(th)=c_j u_j(h)$ in the first case. On $S_1$ both $T_1(h,-)$ and $T_1(th,-)$ vanish. On $S_2$ both give the full product. Thus $T_1(th,z)=tT_1(h,z)$ for every $z\in P_b$. Combining with the separate shift relation gives
$$
       T_1(h,ty)=tT_1(h,y) \qquad(y\in P_{b-1}).
$$
Iteration on monomials and linearity show $T_1(h,z)=zT_1(h,1)$. This is zero or injective. Neither is possible since it kills the nonzero space $S_1$ and is injective on the nonzero space $S_2$.

The verified programs give the matching upper bound of fifteen for all three sizes. The smaller split $3$ by $9$ needs the separate pencil argument since $h$ does not fit on the short input.

## 6. Binary lengths six and six

We now give the first of two computational lower bounds. For binary lengths six and six the search must rule out a formula of length sixteen. The same criterion with different dimensions will apply to lengths five and seven.

Use the 36-dimensional space $M$ of six-by-six matrices. Let $H$ be its Hankel subspace, the span of the eleven matrices $H_k(i,j)=[i+j=k]$ with $0\le i,j\le5$. A bilinear algorithm of length at most $b$ exists exactly when a space spanned by at most $b$ rank-one matrices contains $H$. In one direction read the output coordinates of the algorithm. In the other direction the coefficients expressing the $H_k$ give the output map. If the chosen products are dependent, keep a basis.

Let $A$ be the span of all rank-one matrices already in $H$. It costs no additional dimension to include these in any successful span. The square search enumerates all $63^2=3969$ nonzero binary factor pairs and finds $\dim A=3$. The endpoint evaluations and evaluations at nonzero field elements give these three independent directions. We quotient first by $A$, and record the direction of each remaining product modulo $H$.

In detail put $Q=M/H$ and let $\pi:M\to Q$ be the quotient. For any subspace $L\le Q$ define
$$
 B(L)=\operatorname{span}\{xy^\top:\pi(xy^\top)\in L\},
 \qquad c(L)=\dim B(L)-\dim A.
$$
Only use $L$ generated by represented directions when testing completion. Then $\pi B(L)=L$ and
$$
             c(L)\le\dim H-\dim A+\dim L.
$$
Equality is equivalent to $H\subset B(L)$ by rank-nullity. Thus, for $11\le b\le\dim M$, a rank bound $b$ is feasible exactly when equality occurs for a generated $L$ of dimension $k=b-11$. Indeed a smaller successful span can be extended by arbitrary additional independent product directions, since the images of the matrix units span $Q$. This justifies testing exactly $k$ dimensions. 

**Extension inequality.** Fix a subspace $U$ inside a successful $L$. The one-dimensional extensions $U'$ inside $L$ correspond to projective points of $L/U$. Every product in $B(L)$'s generating set either already projects into $U$ or lies above one of these extensions. Taking spans modulo $B(U)$ gives
$$
     c(L)-c(U)\ \le\ \sum_{U'} (c(U')-c(U)).
$$
Consequently some extension gains at least the ceiling of the left hand side divided by the number of extensions. This requires no independence across the summands. If the required gain is positive, that extension is generated over $U$ by a represented direction. This is the reason a small number of dense subspaces suffices.

**Enumeration.** A binary direction is its own unique nonzero representative. Products differing by $A$ can be identified, leaving 3,780 nonzero product classes above the 3,765 directions.

Assume a successful $L$ exists. Choose thirteen independent products modulo $A$ above it. At least one of the following searches reaches a subspace inside $L$.

1. Enumerate every two-space generated by occupied directions with $c\ge3$. Two distinct occupied directions $x,y$ suffice. The third possible point is $x+y$. Keep one generating pair in increasing order per space.
2. Suppose there is no such two-space in $L$. No point of $L$ can have two different product classes, since we could adjoin a second occupied point. The thirteen chosen projections are distinct and nonzero. There are 78 unordered pairs, with only 31 possible nonzero sums. Two different pairs with equal sum have disjoint endpoints. These four points span a three-space, and the four lifts are independent modulo $A$. None of their three pair sums can be an occupied direction. If one were, a product above it would have to equal the sum of the two lifts modulo $A$ for **both** complementary pairs, by the absence of an eligible two-space. That contradicts independence of the four. Hence the four points are exactly the occupied points in this three-space and $c=4$. Enumerate this case by sorting pairs on their sum, retaining quadruples in increasing order. The standalone check evaluates independence on the actual product matrices.

Starting from either kind of subspace, compute $c(U)$ by elimination. For $h=\dim U<5$ partition all outside products by their nonzero residue modulo $U$ in $Q$. In the binary field each group specifies exactly one extension. Adjoin its products to $B(U)$ and recurse whenever the dimension gain is at least
$$
                \left\lceil\frac{13-c(U)}{2^{5-h}-1}\right\rceil .
$$
The extension inequality proves coverage. At dimension five success needs $c=13$.

| Dimension | Rank $c$ (visits) |
|---:|---|
| 2 | $3$ (33,923) $\quad$ $4$ (10,783) $\quad$ $5$ (27) |
| 3 | $4$ (299,954) $\quad$ $5$ (383,088) $\quad$ $6$ (208,140) $\quad$ $7$ (675) |
| 4 | $7$ (787,689) $\quad$ $8$ (1,128,105) $\quad$ $9$ (24,426) |
| 5 | No qualifying extension |

Counts include repeated visits from different parents. The program stores ranks **including** the three fixed products, so its printed ranks are three larger than $c$. This excludes rank at most sixteen.

## 7. Binary lengths five and seven

Use the same argument with $M$ of dimension $35$. The input lengths have changed, and the eleven output slices still have disjoint nonempty supports. The rank-one matrices in $H$ still span three dimensions, as the enumeration checks.

Here $\dim A=3$ and $r=17$ would need $k=6$ and $c(L)=14$. Choose fourteen independent lifts modulo $A$ in such a space. Their projections are all nonzero. Call a projective point multiple when its fiber has rank at least two modulo $A$.

**Cover.** The program `audit_poly57.cpp` retains all 3,934 products outside $H$. It identifies the quotient using $T_{i,j+1}+T_{i+1,j}$ on the four-by-six internal grid, whose kernel is precisely $H$. Elimination on the original 35 entries computes every span rank.

Suppose the distinct projections among the chosen lifts contain no four distinct points summing to zero. There can be at most ten projections. Otherwise choose eleven. A sum of three distinct chosen points is outside these eleven. Two different triples with equal sum must be disjoint, since a common point would cancel to give either identical triples or a prohibited quadruple. For each of the other 53 possible sums, at most three disjoint triples fit among eleven points. This contradicts $\binom{11}{3}=165>3\cdot53$.

The Lean collision lemma in `ProductSums.lean` proves that distinct unordered pair sums on eleven points are impossible in this group. Two different pairs with the same sum cannot share a point by cancellation.

At least four independent differences of lifts now lie over repeated projections. To see independence, subtract the first lift over each point from every other lift there. These are part of an invertible basis change. The raw check finds $c(P)\le3$ for each point and $c(D)\le5$ for each two-space generated by two multiple points. If all the repeated points were on one such two-space, the differences would lie in a kernel of dimension at most $5-2=3$. With just one multiple point the kernel has dimension at most two. Thus three independent multiple points must occur. The program tries all 216 such starts.

In the remaining case there are four distinct projections summing to zero. Test each set once by ordering its endpoints and matching the first pair sum to the second. If every point is simple, any representative at each gives the same class modulo $A$, and a zero lifted sum cannot arise from the chosen independent lifts. If any point is multiple, keep the start. The check found 993,327 four-point starts.

**Extending the starts.** At dimension $h$ of the projected space $U$ put $g=\lceil(14-c(U))/(2^{6-h}-1)\rceil$. In the binary field the outer part of a one-step extension is one nonzero coset. A qualifying extension contains at least $g$ products there. Its first product in the fixed enumeration has at least $g-1$ later partners whose projection difference lies in $U$. The check indexes all unordered pairs by that difference and counts the smaller endpoint. For $g=1$ it tries every outside direction. In every surviving coset the actual rank gain is computed before recursing. This covers all necessary extensions. The counts below include repeated visits from different parents.

| Dimension | Rank $c$ (visits) |
|---:|---|
| 3 | $4$ (861,688) $\quad$ $5$ (130,116) $\quad$ $6$ (1,658) $\quad$ $7$ (81) |
| 4 | $6$ (12,792,090) $\quad$ $7$ (3,647,752) $\quad$ $8$ (324,234) $\quad$ $9$ (3,030) |
| 5 | $9$ (31,262,307) $\quad$ $10$ (5,777,688) $\quad$ $11$ (51,795) |
| 6 | No qualifying extension |

## 8. A second exclusion by three hyperplanes

### 1. Why these three cuts suffice

Write $w(x)$ for the number of active first forms at nonzero input $x$. Polynomial multiplication by $x$ is injective on seven coefficients, so $w(x)\ge7$. Integers below are binary coordinate masks, constant term first. If a cost-17 program had no slot active at 21 and also at either 6 or 10, each term would contribute at most two to

$$
             w(6)+w(10)+w(12)+2w(21).
$$

Indeed $6\oplus10=12$. The left side is at least 35 while the available total is 34. MixedSlots proves the argument and identifies the twelve possible first forms for such a slot. Reversing coefficient lists and substituting $t\mapsto1+t$ preserve the multiplication tensor with the corresponding output changes. FiveSeven checks the transformations and sends the twelve possibilities to representatives $q=3,4,9$.

Choose the first monomial $p$ with $q(p)=1$. Delete the designated slot. The remaining 16 terms must implement the restriction to $U=\ker q$. On $p$ they must leave a residual of rank at most one. Conversely these conditions suffice by writing any input as $(x-q(x)p)+q(x)p$. This lifting equivalence works over any field. Padding allows smaller costs. The precise kernel conclusion is `FiveSeven.boundary`.

### 2. Projected spaces and keys

Use the four other monomials corrected by $p$ as a basis of $U$. Let $H$ be the span of the eleven output slices in the 28-dimensional space $M$ of $4\times7$ matrices. Both programs independently construct the slices and check $\dim H=11$. An atom is $ab^\top$ with both vectors nonzero. Its ID is $128a+b$ in mask notation. There are 1,905 atoms.

Any projected program expresses $H$ inside the span of at most 16 atoms. Select an independent subfamily spanning those atoms and extend to 16 independent atoms if necessary. Extension is possible because the elementary matrices are atoms. Thus it is sufficient to cover the 16-spaces containing $H$ with an atom basis. A dependent or shorter program would also give such a basis with at least one unused slot. The second program tests this explicitly before doing any lifting.

Work in the quotient $M/H$ of dimension 17. A candidate space is the preimage of a five-space $G$. The **defect** of an atom is its image in the quotient. Let $A$ be the span of atoms in $H$. Its dimension is four for $q=3$ and three for the other representatives. For a subspace $D$ of the quotient let $c(D)$ be the rank, modulo $A$, of all atoms whose defects are in $D$. Then $c(G)$ must equal $s=16-\dim A$, either 12 or 13. Reaching this rank suffices since the preimage has dimension 16. The key is $q$ followed by the greedy lexicographically first five independent atom IDs modulo $H$ in this preimage.

### 3. Coverage of all possible five-spaces

**Case A.** Some two-space $D$ of $G$ has $c(D)\ge3$. Enumerate such lines by two distinct occupied defects. If a single defect already carries three independent classes, pair it with any different occupied defect of $G$, which exists since the defects span $G$.

Suppose the current subspace has dimension $h$ and rank $c$. Its $2^{5-h}-1$ nonzero cosets in $G/D$ account for the missing rank by subadditivity. At least one raises the rank by at least

$$
       g=\left\lceil\frac{s-c}{2^{5-h}-1}\right\rceil .
$$

From rank at least 3 at dimension two, this permits requiring at least 5 at dimension three and at least 8 at dimension four. At each step try all occupied cosets that can supply this gain. If $g\ge2$, there must be $g$ representatives in the coset independent modulo the current span. Each has at least $g-1$ partners whose difference lies outside that span. The pair index stores differences of lifts indexed by the xor of their defects. This includes pairs over one defect at index zero. Requiring $g$ vertices of degree at least $g-1$ can only discard insufficient cosets. Exact Gaussian rank is recomputed at every visited space. If $g\le1$, simply try every occupied nonzero coset once.

**Case B.** No such line exists. Choose 12 independent atom classes modulo $A$ over $G$. Their defects are nonzero, distinct and sum-free. A duplicate together with a defect outside its span, or a triple with zero sum, would give Case A. These 12 points lie in an affine hyperplane missing zero. Here is a direct justification.

If the linear equations sending each point to 1 are inconsistent, a minimal odd dependence exists. It is a circuit, since any proper even dependency could be removed. Its length is at most six in dimension five, hence exactly five by sum-freeness. Its four-dimensional span has as its nonzero elements the five points and their ten pair sums. The latter are forbidden. In the outside coset fix one selected point. The differences from it to the other selected points in the coset must be pair sums, never singletons. These two-element subsets of the five must pairwise intersect. Two disjoint pairs differ by the remaining singleton, which is forbidden. An intersecting family has at most four pairs, since it is contained in a star or a triangle. Hence there are at most five points inside and five outside, a contradiction.

The affine four-space contains at most four omissions. They lie in an affine hyperplane within it, so the opposite half is a full affine three-cube. Its eight points are among the independent lifts, giving $c\ge8$ on its four-dimensional linear span. The code enumerates every needed cube as two parallel affine squares. In the three-dimensional direction space choose the two smallest nonzero masks $d,e$. Split each square into two pairs differing by $d$. The smaller cross-difference is $e$. In the coset of directions connecting the two squares every difference is larger than $e$. These are exactly the ordering filters in `affine_cubes`. The square containing zero is never needed. Continue from the four-space as in Case A.

### 4. Independent reconstruction and extensions

`hyperplane_lifts.cpp` reconstructs the 16-space from the slices and five IDs using elimination from the opposite end of the word. It tests every atom for membership and recursively enumerates all independent 16-subsets. For each such basis the expressions for the output slices uniquely specify the output vectors $w_i$. A zero $w_i$ would invalidate the argument reducing all original programs to bases. None occurs.

On the missing monomial each of the sixteen first forms has a free bit $\epsilon_i$. For the seven columns test whether

$$
        T_p-\sum_i \epsilon_i w_i b_i^\top
$$

has rank at most one. Over the binary field all its nonzero columns must coincide. The recursion processes one column at a time and branches on all unassigned bits affecting that column. Later choices cannot change earlier columns. Ordering columns by how few new bits they use only changes running time. The positive control replaces $T_p$ by a rank-one matrix, for which all-zero extension bits always work.

| Cut | Spaces | Atom bases | Unused slots detected | Lifts |
|---:|---:|---:|---:|---:|
| 3 | 1,809 | 335,436 | 0 | 0 |
| 4 | 3,309 | 608,891 | 0 | 0 |
| 9 | 1,889 | 262,214 | 0 | 0 |
| Total | 7,007 | 1,206,541 | 0 | 0 |

The finite catalogue is supplied. The replay regenerates the keys and compares them with the file before checking the extensions. The upper data are verified on every coefficient. The largest remaining trust cost is coverage of the projected spaces. The independent direct search in Section 7 uses a different coverage argument.

## 9. What has been verified

The theorem `ElevenTable.ten` states ten exact ranks. The theorem `ElevenTable.boundary` establishes an equivalence. The full twelve-entry table is correct if and only if there is no lift in the three cases of Section 8 and no set of sixteen binary factor pairs whose outer products span a space containing all the six-by-six Hankel slices. This statement includes the two upper bounds. It leaves the two negative claims to the finite computations.

For the square, `Six.representation` encodes the two lists of linear forms by six-bit masks and pads a set of distinct pairs to size sixteen if necessary. The universe permits zero forms. Conversely `Six.realization` expands the eleven coefficient slices in the indicated span and assembles the output vectors. Throwing away zero products or dependencies cannot increase the dimension in Section 6. Additional Lean files check a family of 878 restrictions on a putative square solution. These restrictions are supplementary and do not exclude every candidate.

The direct searches in `audit_poly6.cpp` and `audit_poly57.cpp` generate their inputs internally. The hyperplane program regenerates its catalogue, compares the keys with the recorded file, tests a positive control and checks all extensions. The release includes the logs. These computations depend on the mathematical coverage arguments, implementations and execution environment. They have no status as kernel proofs of the two exclusions.

## References

* C. Wang. [Automated Lower Bounds for Bilinear Complexity over Finite Fields](https://arxiv.org/abs/2603.07280v11). arXiv:2603.07280v11 (2026). See Theorem 2 and Table 1, including references 27 and 4 there for the square upper bounds.
* S. Covanov. [Improved method for finding optimal formulae for bilinear maps in a finite field](https://arxiv.org/abs/1705.07728). arXiv:1705.07728 (2017).
