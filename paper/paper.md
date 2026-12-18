# Exact tensor ranks for polynomial multiplication over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

**Abstract.** We give an exact formula for the tensor rank of full polynomial multiplication over a finite field in a range that includes unequal input lengths. The lower bound measures how much each scalar product violates the shift identity $(tx)y=x(ty)$. It matches interpolation at rational and quadratic places. We also determine all ranks with eleven output coefficients over the two smallest fields. Balancing the inputs can lower binary rank. Lean verifies the general theorem and ten of the twelve small minima. Two binary lower bounds use exhaustive computations.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, code, Lean formalization and writing. A separate Codex session reviewed this version. See the [contribution and review record](https://github.com/joshnunley/polynomial-multiplication-tensor-rank/blob/v0.2.0/AI_USE.md). Independent human verification and peer review remain open.

## 1. Main results

Over $\mathbb F_q$ let $P_j$ denote the polynomials of degree less than $j$. Write $R_q(a,b)$ for the least $r$ admitting a fixed formula valid for every $x\in P_a$ and $y\in P_b$. We require
$$
                        xy=\sum_{i=1}^r u_i(x)v_i(y)w_i.
$$
The two lists of linear forms are unrestricted and $w_i\in P_{a+b-1}$. Only scalar products between the two inputs are charged. The entire product is required.

**Theorem 1.** Write $a=m+1$, $b=n+1$, $m\le n$ and $s=m+n$. Assume $a\ge q$. Put
$$
  c=\left\lceil\frac{s-q}{2}\right\rceil,\qquad
  e=\max\left\{\left\lceil\frac n2\right\rceil,\left\lfloor\frac{s}{3}\right\rfloor+1\right\}.
$$
Then $R_q(a,b)\ge s+1+\min(c,e)$. If $c\le e$ and $s\le q^2$, then
$$
                       R_q(a,b)=s+1+c.
$$

In particular the formula holds for **every $q\ge4$ and $q\le a\le b$ with $s\le3q+4$**. If $a=q$ or $a=q+1$, it holds all the way to $s=q^2$. For instance, over $\mathbb F_4$ equal lengths $7,8,9$ require exactly $17,20,23$ products, respectively.

**Theorem 2.** For $a+b=12$ the ranks are as follows, up to exchanging factors.

| Lengths | $1,11$ | $2,10$ | $3,9$ | $4,8$ | $5,7$ | $6,6$ |
|:--|--:|--:|--:|--:|--:|--:|
| $\mathbb F_2$ | 11 | 15 | 17 | 17 | **18** | **17** |
| $\mathbb F_3$ | 11 | 14 | 15 | 15 | 15 | 15 |

The two bold entries use external searches for their lower bounds. Theorem 1 supplies the last four ternary lower bounds in a single calculation.

## 2. How a shift detects the extra products

The $s+1$ coefficients of the output already require $s+1$ independent products in any formula. To measure the excess, take the difference between shifting the left input and shifting the right one. Each individual term gives a matrix on $P_m\times P_n$,
$$
 D_i(x,y)=u_i(tx)v_i(y)-u_i(x)v_i(ty),\qquad
 k=\dim\langle D_1,\ldots,D_r\rangle .
$$
These matrices have rank at most two. The identity $(tx)y=x(ty)$ says that $\sum_i w_i D_i=0$ coordinate by coordinate. Every output monomial occurs as a product, so the $w_i$ span $P_{s+1}$. Thus there are $s+1$ independent relations and
$$
                              r\ge s+1+k.
$$

There is a matrix interpretation. For a scalar output slice $M$, the shift sends its coefficient array to $(M_{i+1,j}-M_{i,j+1})_{i,j}$. Its kernel consists of the Hankel matrices, constant on antidiagonals. These are exactly the span of the product's output slices. The dimension $k$ therefore counts the extra directions in the span of the $u_i v_i^\top$ beyond those slices.

**The test space.** Set $h=t^q-t$ and $Z=hP_{s-q}$. Elements of $Z$ vanish at every point of the field and have zero coefficient at degree $s$. This distinction matters. A rational evaluation costs nothing in shift dimension, and we want to detect exactly the part of the product that rational evaluations miss.

For any $i$ and $y\in P_n$ with $D_i(-,y)=0$ and $v_i(y)\ne0$, put $\lambda=v_i(ty)/v_i(y)$. Then $u_i(tx)=\lambda u_i(x)$ for all $x\in P_m$. Thus $u_i(t^j)=\lambda^j u_i(1)$ for $0\le j\le m$. This is evaluation at a field element up to a scalar. The identity $\lambda^q=\lambda$ will make these terms vanish on our test.

### The boundary case of length $q$

Here $m=q-1$ and $s-q=n-1$. Suppose $2k<n-1$. We will find a nonzero $y\in P_{n-1}$ such that
$$
 D_i(-,y)=0\ \text{for every }i,\qquad
 D_i(-,ty)=0\ \text{if }\operatorname{rank} D_i\le1.
$$
First choose a basis of the span of all the rank-one matrices from among them. Extend to a basis of the full span from the remaining generators. A rank-one basis matrix imposes at most two scalar conditions, one on $y$ and one on $ty$. Each other basis matrix imposes at most two on $y$. This proves existence.

Compute $hy$ as the difference of the products $t^{q-1}(ty)$ and $t\,y$. When $v_i(y)\ne0$ the two slot values agree by $\lambda^q=\lambda$. When $v_i(y)=0$ but $v_i(ty)\ne0$, the first test forces $u_i$ to vanish on $P_m$. Now $D_i(x,z)=u_i(tx)v_i(z)$ has rank at most one, so the second test forces $u_i(t^m)v_i(ty)=0$ as well. All slots cancel, contradicting $hy\ne0$. Thus $2k\ge n-1$, giving $k\ge c$.

### Longer inputs

Suppose $m,n\ge q$ and $2k<s-q$. We must show $k\ge e$. Separate zero matrices and repeatedly split the other generators into two nonempty families whose spans meet only at zero, until no such split remains. Call the final groups components. Their spans form a direct sum, so the shift identity holds separately in each group, including the zero group.

Each group's partial output is therefore $B_C(xy)$ for a linear map $B_C$ on $P_{s+1}$. Indeed moving a power of $t$ between two monomials leaves that output unchanged, so it depends only on their total degree. Hence $\sum_C B_C=I$.

**A missing row direction.** In a component of span dimension $d$, let $p$ be the dimension of the combined row space in $P_n^*$. A basis gives $p\le2d$. If $p<n$, take the common right kernel $Y\subset P_n$ of dimension $n-p$. The evaluation calculation above gives $u_i(hf)=0$ whenever $y\in Y$, $v_i(y)\ne0$ and $f\in P_{m-q+1}$. Hence
$$
           B_C\big(hP_{m-q+1}Y\big)=0.
$$
Products of spaces mean linear spans. This subspace of $Z$ has dimension at least $\dim Y+m-q$. Before multiplying by $h$, start with $Y$ and adjoin the first $m-q$ positive shifts of a member of highest degree. Each adds a new leading degree. Thus $\operatorname{rank}(B_C|_Z)\le p\le2d$.

The same estimate holds if the column space is proper. The ranks must sum to at least $\dim Z=s-q>2k$, so **one component fills both spaces**. For it $2d\ge n$.

**How much space can a component occupy?** Write $\chi$ for the sum of the combined row and column dimensions. In any relation $M_1+\cdots+M_l=0$ the family in the relation has $\chi\le\sum_i\operatorname{rank} M_i$. The summation map on the external direct sum of the column spaces has image the combined column space. Its kernel contains the image of $y\mapsto(M_i y)_i$, of dimension the combined row dimension.

Start a basis of our component span with a matrix of minimum nonzero rank $\rho$, either one or two, and complete it from the generators. This first vector need not be one of the generators. Its cost in $\chi$ is $2\rho$. Until the basis is exhausted, some generator uses both old and new basis vectors, since otherwise the family splits. Write it as a nonzero old part $A$ plus a combination of $j\ge1$ new vectors with nonzero coefficients. Apply the relation bound. The old spaces already contain both spaces of $A$, so the increase in $\chi$ is at most
$$
        \operatorname{rank} A+2j+2-2\operatorname{rank} A\le(4-\rho)j.
$$
Thus $s=\chi\le 2\rho+(4-\rho)(d-1)$. For $\rho=2$ this is $2d+2$, impossible since $2k<s-q$ and $q\ge2$. For $\rho=1$ it gives $s\le3d-1$. Together with $2d\ge n$ this proves $k\ge d\ge e$.

## 3. Matching the lower bound

Suppose $c\le e$ and $s\le q^2$. Use all $q$ finite rational points and $c$ distinct monic irreducible quadratics. Include the point at infinity exactly when $s-q$ is even. We need $2c$ degrees from the quadratics. This fits the available $q^2-q$, since that number is even. Indeed of the $q^2$ monic quadratics, $q(q+1)/2$ split, one for each unordered pair of roots with repetition.

At infinity multiply the leading coordinates in degrees $m$ and $n$. At each finite point multiply the two values. At a quadratic place reduce each input modulo its polynomial, getting $a+bt$ and $d+ft$. The products
$$
                     ad,\qquad bf,\qquad (a+b)(d+f)
$$
suffice to recover the product residue linearly. In total we know $s+1$ coordinates. A polynomial in the kernel is divisible by every finite modulus, hence by their product, of degree $s+1$ without infinity or $s$ with it. In the latter case the top coefficient also vanishes. Thus the data determine the product by linear inversion at cost $s+1+c$. This proves Theorem 1.

**One extra direction per quadratic.** Write $f,g$ for the two coordinate forms modulo $t^2+\alpha t+\beta$. Multiplication by $t$ takes $(f,g)$ to $(-\beta g,f-\alpha g)$. Put $\Delta(x,y)=f(x)g(y)-g(x)f(y)$. The three products above have shift matrices
$$
                 \beta\Delta,\qquad \Delta,\qquad (1+\alpha+\beta)\Delta.
$$
Rational evaluations have shift zero. Thus this construction has $k\le c$, and Section 2 forces equality when $c\le e$.

**Reading the range.** If $m=q-1$ or $m=q$, then $c\le\lceil n/2\rceil$. More generally, if $s\le3q+4$, write $s=3u+v$ with $0\le v\le2$. Then $u+v\le q+2$, so $c\le u+1$. Also $3q+4\le q^2$ for $q\ge4$.

**Example.** Over $\mathbb F_4$ at lengths $9,9$ we have $s=16$ and $c=e=6$. All six quadratics and all five rational points are used. They give $17$ coordinates at cost $5+3\cdot6=23$. A formula with $22$ products would have $k\le5$. The twelve-dimensional test space would then force a component of dimension at most five filling two eight-dimensional spaces, while the component estimate permits at most fourteen dimensions in total.

**Comparison.** At equal degrees $N$, the price $s+1+c$ is $3N+1-\lfloor q/2\rfloor$. [Kaminski and Bshouty](https://dl.acm.org/doi/10.1145/58562.59306) give this value for $q/2<N\le q+1$, as summarized by [Wang, p. 2](https://arxiv.org/pdf/2603.07280v11#page=2). Theorem 1 also applies to unequal degrees. The gain here concerns finite ranges. For fixed $q$ and large equal degrees [Kaminski's asymptotic bound](https://epubs.siam.org/doi/10.1137/S0097539704442118) is stronger. We make no priority claim.

**Where the table needs separate formulas.** For $q=3$, $s=10$ and $2\le m\le5$ we have $c=4$ and $e\ge4$, giving $R_3\ge15$ throughout. But $10>3^2$, so the interpolation argument runs out of quadratics. Explicit formulas supply all four upper bounds.

## 4. Eleven coefficients over the two smallest fields

[Wang, Theorem 2 and Table 1](https://arxiv.org/pdf/2603.07280v11#page=4) gives $16\le R_2(6,6)\le17$ and $14\le R_3(6,6)\le15$, crediting the upper bounds to Montgomery and to Barbulescu, Detrey, Estibals and Zimmermann respectively. Theorem 2 closes these particular intervals. To see why balancing can reduce rank, it suffices to compare the lower bound $18$ at lengths $5,7$ with the upper bound $17$ at $6,6$.

### All twelve constructions

The formulas appear in `ElevenProducts.lean` and `eleven-products.json`. For key $p,a$ take $b=12-a$ and read each triple $(u,v,w)$ as vectors of lengths $a,b,11$ via base-$p$ digits, least significant first. The Lean and Python checks expand their respective lists on all pairs of basis vectors, including every zero coefficient. The identities
$$
 \sum_{\ell=1}^r u_{\ell i}v_{\ell j}w_{\ell k}=[i+j=k]
 \quad(0\le i<a,\ 0\le j<b,\ 0\le k<11)
$$
suffice by bilinearity.

There is a short construction for $18$. Over $\mathbb F_2$ use infinity and the finite moduli
$$
                    t,\ t+1,\ t^2+t+1,\ t^3+t+1,\ t^3+t^2+1.
$$
These are pairwise coprime of total degree ten. Again the leading coefficient and all finite residues determine the degree-ten product. At degree $d$ use $d$ diagonal products and one product of sums for every pair of basis elements. Subtract the two diagonals to recover the sum of the cross terms. The cost is $3+3+6+6=18$.

### Five elementary lower bounds

**Length one.** The eleven independent output coordinates require eleven products.

**Length two.** Multiplication by any nonzero left input is injective on the ten right coefficients. At least ten products must survive. Sum over the $p+1$ projective inputs. A nonzero linear form contributes on $p$ inputs, whence $pr\ge10(p+1)$. This gives fifteen over the binary field and fourteen over the ternary field.

**Binary length three.** All seven nonzero left inputs have at least nine surviving products. With at most sixteen terms the total is at least $63$ and at most $64$. It is divisible by four since each nonzero form is active four times. Thus six counts are nine and one is ten. But the parity of the count is a linear form, the sum of the left forms. It is odd either zero or four times, never six. This proves $r\ge17$.

Together with the shift argument, this leaves three binary entries. The next section handles $4,8$ by linear algebra. Sections 6 and 7 give the two computational exclusions.

## 5. Binary lengths four and eight

Suppose a formula uses sixteen products, padding with zeros if necessary. Write
$$
                         xy=\sum_i U_i(x)V_i(y)W_i.
$$
Masks encode polynomials with constant term in bit zero. Write $X_j,Y_j,Z_j$ for mask $j$ at lengths $4,8,11$ and $f_j$ for the dot product with mask $j$. Use $[k]$ for coefficient $k$.

### Which left form can repeat?

For nonzero $x$, at least eight indices are active, meaning $U_i(x)=1$. At equality call $x$ **tight**. The active $V_i$ then form a basis of the dual and the corresponding dual vectors satisfy $xy_i=W_i$, since multiplication by $x$ is injective.

Suppose two left forms vanish on $H=\ker f_s$, $s\ne0$. The active counts on its seven nonzero inputs sum to at least $56$. Each of the other fourteen terms contributes at most four. Thus every input there is tight and no third left form vanishes on $H$.

Take four distinct nonzero inputs $D\subset H$ summing to zero. Each term is active zero, two or four times. At least two are active on all four, since $32>4+13\cdot2$. Their two outputs span a plane $W$ of common multiples. Their two right forms give a linear map $L$ such that $w\mapsto L(w/x)$ is the **same isomorphism** on $W$ for every $x\in D$.

Homogenize the inputs to degrees three and seven. Interchanging variables and adding one variable to the other preserve multiplication. On the four-bit masks of the left forms these operations reverse the bits and send $s$ to the four dot products with $1,3,5,15$, respectively. This gives four orbits besides $\{6\}$.

| Representative | Orbit | Four inputs $D$ |
|---:|---|---|
| 1 | 1, 8, 15 | 4, 6, 12, 14 |
| 2 | 2, 3, 4, 5, 10, 12 | 1, 5, 9, 13 |
| 7 | 7, 9, 14 | 8, 11, 13, 14 |
| 11 | 11, 13 | 3, 7, 9, 13 |

For mask 1 the first three inputs have reciprocals summing to zero, contradicting the common isomorphism. For masks 2 and 7 the homogeneous least common multiples have degrees ten and eleven, so common outputs of degree ten cannot span a plane.

**The remaining orbit.** For mask 11 dehomogenize. We have $X_9=X_3 X_7$ and $X_{13}$ coprime to $X_9$. Thus $W=X_9X_{13}P$ for a plane $P\subset P_3$, since division by $X_3$ must have degree at most seven. Dividing instead by $X_9,X_7,X_3$ gives $X_{13}$ times $1,1+t,1+t+t^2$ times the same $f\in P$. Hence $f\mapsto L(X_{13}f)$ is injective on $P$ and kills $tP+t^2P$. Then $P,tP,t^2P$ form a direct sum, since $P\cap tP=0$ also implies $tP\cap t^2P=0$. Six dimensions cannot fit in $P_5$.

The Lean proof checks the fourteen masks individually with coefficient certificates. This orbit argument gives a shorter hand check.

### Two endpoint evaluations

A zero left form would force all nonzero ones to equal $f_6$, which is impossible. Hence $f_6$ occurs twice and every other nonzero form once. Use their masks as indices and call the extra term $0$.

If a slot contributes to the constant coefficient, solve that coefficient identity for the slot product and substitute it throughout. This replaces its product by $[0]x[0]y$. The left multiset must stay fixed, so only slot 1 can contribute and $V_1(y)=[0]y$. Likewise $V_8(y)=[7]y$.

At the tight input $X_6$ the active slots are $2,3,4,5,10,11,12,13$. Slots 11 and 13 are also active at $X_1,X_8,X_{15}$, all tight. Intersecting the four image spaces leaves the nonzero masks $120,136,240$. Dividing by $X_6$ gives $20,60,40$. Thus the two selected preimages form a basis of $\langle Y_{20},Y_{40}\rangle$. The other six active forms vanish on this plane.

### Two rows of the residual

Write $T_i=V_i(y)W_i$ and $R=T_0+T_6$. At coefficients 1 and 2 discard outputs active at $X_8=t^3$, since each is divisible by $t^3$. At 9 and 8 discard those active at $X_1$, of degree at most seven. Reading the masks gives these identities.

| Left mask $x$ | Coefficients | Terms giving $X_x y$ there |
|---:|---|---|
| 3 | 1, 2 | $R+T_1+T_2+T_5$ |
| 12 | 9, 8 | $R+T_8+T_4+T_{10}$ |
| 2 | 1, 2 | $R+T_2+T_7+T_3$ |
| 4 | 9, 8 | $R+T_4+T_{14}+T_{12}$ |

At $Y_{20},Y_{40}$ the first two rows reduce to $R$. Multiplying by $X_3$ and $X_{12}$ shows that $([2]R,[8]R)$ gives $(1,0)$ and $(0,1)$ respectively. Both $[1]R$ and $[9]R$ vanish there. The two outputs span the image of $R$, of dimension at most two, so $[1]R=[9]R=0$ identically. The map from $(V_0,V_6)$ to $([2]R,[8]R)$ is invertible.

### One dual vector finishes the proof

At $X_{15}$ the active slots are $1,2,4,7,8,11,13,14$. Let $z_i$ be the dual right vector for slot $i$. In row three on $z_1$, coefficient 1 of $tz_1$ is $V_1(z_1)=1$. Only $T_3$ can contribute, so $[1]W_3=1$. Likewise row four on $z_8$ gives $[9]W_{12}=1$.

Take $z=z_{13}$. From the three choices for $W_{13}=X_{15}z$ we have $z=Y_8,Y_{16}$ or $Y_{24}$. In the last two rows $T_2,T_7,T_4,T_{14}$ vanish by duality. All displayed coefficients of $tz,t^2z$ are zero. Coefficients 1 and 9 force $V_3(z)=V_{12}(z)=0$, then 2 and 8 force $V_0(z)=V_6(z)=0$.

Of the slots $0,2,3,6,7,10,11,14,15$ active at $X_2=t$, only **10 and 15** remain. Both are active at the tight input $X_7=1+t+t^2$. Hence $X_7$ divides $tz$, impossible for $t^4,t^5$ or $t^4(1+t)$.

## 6. One search for five binary problems

The last two lower bounds require computation. Both ask whether a span of product matrices can contain the output slices at a specified cost. We also need all solutions to three smaller instances for a second check of the rectangular case. Our starting point is the matrix-space formulation also used by [Covanov](https://arxiv.org/abs/1705.07728).

### Completion modulo the output slices

Let $M$ be the space of matrices of the input format and $H$ the span of the output slices. For the full product, $H$ has basis $H_k(i,j)=[i+j=k]$. The three restrictions in Section 7 also have $\dim H=11$. An **atom** is a nonzero binary product matrix $uv^\top$.

Fix $11\le b_0\le\dim M$. Cost at most $b_0$ is equivalent to containment of $H$ in the span of $b_0$ atoms. Read the output coordinates to obtain containment. Conversely, expressions of the slices in the span give the recombination coefficients. We may take an independent family of exactly $b_0$ atoms, by discarding dependencies and extending with matrix units.

Write $A$ for the span of atoms in $H$. For each atom outside $H$ record its class modulo $A$ and its **defect** modulo $H$. The class determines the defect. Retain distinct classes even when their defects agree. For $U\le M/H$ let $B(U)\le M/A$ span all classes with defect in $U$ and put $c(U)=\dim B(U)$. A solution exists exactly when
$$
        \dim L=k=b_0-11,\qquad c(L)=s=b_0-\dim A
$$
for some $L\le M/H$. Indeed a successful atom span is the preimage of such an $L$. Conversely $B(L)$ lies in the preimage modulo $A$, and the dimension test says it fills it.

| Instance | $b_0$ | $\dim A$ | $k$ | $s$ | Classes |
|---|---:|---:|---:|---:|---:|
| $6\times6$ | 16 | 3 | 5 | 13 | 3,780 |
| $5\times7$ | 17 | 3 | 6 | 14 | 3,700 |
| Cut 3 | 16 | 4 | 5 | 12 | 1,646 |
| Cuts 4 and 9 | 16 | 3 | 5 | 13 | 1,692 each |

### Starting subspaces

Choose $s$ independent classes over a successful $L$. Put $d=s-3$. In each row
$$
       \binom d3 > (2^k-d)\lfloor d/3\rfloor.
$$
For example, at $5\times7$ this is $165>53\cdot3$.

* With at least $d$ distinct defects, select $d$. Four distinct defects must sum to zero. Otherwise each triple sum lies outside the selection, and triples giving the same sum are disjoint by cancellation. There would be at most $\lfloor d/3\rfloor$ triples for each outside sum. Enumerate the four defects as two pairs of equal sum. Their span $U$ has dimension three and $c(U)\ge4$.
* With fewer than $d$ distinct defects, reserve one class per defect. At least four classes remain. Choose four of them and let $U$ span their defects. If these occupy $j$ distinct defects, the four classes and their $j$ reserves are independent. Thus $c(U)\ge j+4\ge\dim U+4$. Enumerate spans of one to four defects with multiple classes, testing this last inequality.



### Extending a starting subspace

Suppose $U\subsetneq L$ has dimension $h$. The $2^{k-h}-1$ nonzero cosets in $L/U$ account for all missing classes. Their gains in dimension modulo $B(U)$ sum to at least $s-c(U)$ by subadditivity. Some coset therefore gains at least
$$
                  g=\left\lceil\frac{s-c(U)}{2^{k-h}-1}\right\rceil.
$$
For example, at $5\times7$ with $h=3$ and $c(U)=4$, seven cosets must supply ten more dimensions, so some coset supplies at least two. Try every occupied outside coset meeting the threshold, adjoining one defect from that coset to $U$. This recursion reaches every successful $L$.

To test a coset cheaply, take its first class $x$. Its span together with $B(U)$ and all differences $y-x$ gives the enlarged span. The contribution of $x$ is exactly one, since the differences project into $U$. We need at least $g-1$ other classes whose differences from $x$ lie outside $B(U)$. A difference that is itself an atom class already belongs to $B(U)$ and can be skipped. The program indexes pairs by the sum of their defects, including sum zero. This filter only saves work. Exact elimination on the entire coset decides the gain.

The computation reaches no successful space in the first two rows of the table. Together with the upper formulas this gives $R_2(6,6)=17$ and $R_2(5,7)=18$. The remaining rows produce positive solutions, used next.

## 7. Lifting three hyperplane restrictions

### Why these three cuts suffice

Write $w(x)$ for the number of active first forms at nonzero input $x$. Polynomial multiplication by $x$ is injective on seven coefficients, so $w(x)\ge7$. Integers below are binary coordinate masks, constant term first. Assume a cost-17 program has no term active both at 21 and at one of 6 or 10. Each term contributes at most two to

$$
             w(6)+w(10)+w(12)+2w(21).
$$

Indeed $6\oplus10=12$. The left side is at least 35 while the available total is 34. MixedSlots proves the argument and identifies the twelve possible first forms for such a slot. Reversing coefficient lists and substituting $t\mapsto1+t$ preserve the multiplication tensor with the corresponding output changes. FiveSeven checks the transformations and sends the twelve possibilities to representatives $q=3,4,9$.

Choose the first monomial $p$ with $q(p)=1$. Delete the designated slot. The remaining 16 terms must implement the restriction to $U=\ker q$. On $p$ they must leave a residual of rank at most one. Conversely these conditions suffice by writing any input as $(x-q(x)p)+q(x)p$. This lifting equivalence works over any field. Padding allows smaller costs. The precise kernel conclusion is `FiveSeven.boundary`.

### Projected spaces and keys

Use the four other monomials corrected by $p$ as a basis of $U$. Let $H$ be the span of the eleven output slices in the 28-dimensional space $M$ of $4\times7$ matrices. Both the search and the lifting program construct the slices and check $\dim H=11$. An atom is $ab^\top$ with both vectors nonzero. Its ID is $128a+b$ in mask notation. There are 1,905 atoms.

A projected program expresses $H$ inside the span of at most 16 atoms. Select an independent subfamily spanning those atoms and extend to 16 independent atoms if necessary. Extension is possible because the elementary matrices are atoms. Thus it is sufficient to cover the 16-spaces containing $H$ with an atom basis. A dependent or shorter program would also give such a basis with at least one unused slot.

Section 6 enumerates these spaces. Each key is the cut mask followed by the five lexicographically first independent atom IDs chosen greedily modulo $H$ in the candidate space. Identical classes modulo $A$ have the same defect, so only their least ID is needed for this key.

### Reconstructing the spaces and testing extensions

`hyperplane_lifts.cpp` reconstructs the 16-space from the slices and five IDs by high-bit elimination. It tests every atom for membership and recursively enumerates all independent 16-subsets. For each such basis the expressions for the output slices uniquely specify the output vectors $w_i$. No $w_i$ is zero. Thus no shorter or dependent projected program occurs, and the bases exhaust the possibilities up to order.

Write $T_p$ for multiplication by the missing monomial. With right forms $b_i$, each of the sixteen left forms has one free bit $\epsilon_i$ at $p$. Test whether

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

None of the bases lifts. Because every putative seventeen-product formula would give a lift at one of these cuts, this proves the rectangular exclusion by a second route.

## 8. Verification and scope

**General theorem.** `ShiftSpace.length_lower` and `ShiftSpace.lengths_capacity` in `UBridge.lean` are the two parts of Theorem 1. The proof treats arbitrary finite fields, including nonprime orders. `ShiftSpace.costs_eq` checks that testing the monomial pairs and asking for a formula on every input give the same set of costs.

**The twelve entries.** `ElevenTable.ten` states ten exact minima. `ElevenTable.boundary` proves that Theorem 2 is equivalent to the conjunction of two finite exclusions. One forbids a lift in the three hyperplanes of Section 7. The other forbids a set of sixteen binary factor pairs whose outer products span a space containing all eleven six-by-six Hankel slices.

For the square, `Six.representation` encodes both lists of forms by six-bit masks and pads the distinct pairs to size sixteen if needed. Zero forms are allowed. Conversely `Six.realization` expands the slices in this span to recover the output vectors. The completion argument in Section 6 discards zero products and dependencies. Separate Lean files verify 878 restrictions on possible square solutions. Those tests leave cases open.

**Executable evidence.** The default program `flats.cpp` constructs all five search inputs internally. Its direct and hyperplane searches share code and the covering argument of Section 6. A separate lifting program reconstructs the catalogue entries and checks extensions, including a positive control. The original three search programs remain available for comparison. They agree on both exclusions and reproduce the same catalogue. The two computational lower bounds depend on the coverage argument, software and execution. Neither exclusion has been proved in Lean.

## References

* M. Kaminski and N. H. Bshouty. [Multiplicative complexity of polynomial multiplication over finite fields](https://dl.acm.org/doi/10.1145/58562.59306). Journal of the ACM 36 (1989), 150–170.
* M. Kaminski. [A lower bound on the complexity of polynomial multiplication over finite fields](https://epubs.siam.org/doi/10.1137/S0097539704442118). SIAM Journal on Computing 34 (2005).
* S. Covanov. [Improved method for finding optimal formulae for bilinear maps in a finite field](https://arxiv.org/abs/1705.07728). arXiv:1705.07728 (2017).
* C. Wang. [Automated Lower Bounds for Bilinear Complexity over Finite Fields](https://arxiv.org/abs/2603.07280v11). arXiv:2603.07280v11 (2026). See Theorem 2 and Table 1, including references 27 and 4 for the square upper bounds.
