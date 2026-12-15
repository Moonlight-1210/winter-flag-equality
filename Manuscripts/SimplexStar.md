# A local simplicial condition and a sharp relative gap

*Research draft, 15 December 2026. The classification of globally simplicial two-level polytopes is due to Grande. The proof below starts with one facet and its neighbors. The volume and extension arguments are paper proofs.*

## 1. Local hypothesis

Suppose $P$ is a real two-level $d$-polytope, $d\ge2$. Suppose **one** facet $F$ is a simplex and every other facet meeting it along a ridge is also a simplex. Define
$$
 \rho(P)=\frac{(d!)^2 |P|\,|(P-P)^\circ|}{\mathcal F(P)}.
$$

**Theorem.** There are integers $m\ge1$ and $p\ge2$ with $d=m(p-1)$ such that $P$ is affinely equivalent to a free sum of $m$ copies of a $(p-1)$-simplex, with the barycentres identified. Moreover
$$
  \rho(P)=\frac{m(p-1)+1}{p}\int_{\mathbb R} f_p(t)^m\,dt,        \tag{1}
$$
where $f_p$ is the density of the sum of $p$ independent uniforms on $[0,1]$. Either $P$ is a simplex or a cross-polytope, in which case $\rho=1$, or
$$
                 \rho(P)\le 11/12.
$$
Equality at $11/12$ holds precisely for the free sum of two triangles with coinciding barycentres.

[Grande, *On k-level matroids*, Corollary 2.3.8](https://d-nb.info/1080171061/34#page=51) classifies the combinatorial types under the global assumption that every facet is a simplex. We use the local assumption to get the actual affine coordinates. The sharp bound concerns this subclass. The [one-relation examples](CircuitRatio.md) show how the behavior changes if the two-level hypothesis is removed.

## 2. From the facet neighborhood to equal blocks

Write the vertices of $F$ as $v_1,\ldots,v_d$ and the remaining vertices as $y_1,\ldots,y_m$. Normalize a height $h$ to be zero on $F$ and one on the remaining vertices. For each $i$ the other facet at the ridge opposite $v_i$ has a binary affine slack $r_i$ restricting to the $i$th barycentric coordinate on $F$. Since that facet is a simplex, it contains exactly one of the $y_j$. Thus $r_i(y_j)=0$ for exactly one index $j$ and the remaining values are one.

Put $G_j=\{i:r_i(y_j)=0\}$. These sets partition $[d]$, and they have the same size $p-1$ since $\sum r_i$ equals one on $F$ and is constant on the other height level. In particular none is empty. The vectors
$$
                      y_j+\sum_{i\in G_j} v_i
$$
are independent of $j$. To check the equality, divide by $p$ and test with $h,r_1,\ldots,r_d$. The height is $1/p$ and every row also has value $1/p$. These affine functions separate points, since on the facet hyperplane the $r_i$ give barycentric coordinates and the height detects the remaining direction.

Write $B_j=\{y_j\}\cup\{v_i:i\in G_j\}$. Translating their common barycentre to zero, each block spans a subspace of dimension at most $p-1$. Together they span the full dimension $m(p-1)$, so each is a simplex and the sum of their spans is direct. This proves the asserted affine form. Conversely in this model the vertex evaluations of affine functions are precisely the arrays with the same sum in every block. Indeed these $m-1$ independent equations hold and leave dimension $mp-m+1=d+1$. Any proper face misses a vertex in every block by evaluating its exposing slack. Conversely arbitrary omissions of at least one vertex per block define a face whenever some vertices remain, by assigning nonnegative slacks with total one in each block supported exactly on the omissions. Hence each facet omits one vertex per block and has a binary slack. There are $p^m$ simplex facets, giving $\mathcal F=p^m d!$.

## 3. Volume formula

Delete one specified vertex in each of the first $m-1$ blocks, retaining the last block in full. The $d+1$ remaining vertices form an affine basis by the common-sum rule. Write $L$ for the absolute determinant of their augmented columns. Its value is independent of the choices of deleted vertices by permutations inside the blocks, which induce affine automorphisms of $P$.

The $p^{m-1}$ resulting simplices cover $P$ with disjoint interiors. Given a nonnegative barycentric representation, in each block except the last subtract its least coefficient from every entry of that block and add the same quantity to every entry in the last block. This preserves the point and the total mass. Any two representations differ by blockwise constants of total sum zero, so the normalized representation is unique. A tie places the point on a common boundary. Consequently $d!|P|=p^{m-1}L$.

Evaluate the body $E(P)$ of affine functions with values in $[0,1]$ on the chosen affine basis. This contributes a factor $L$ to its volume in coefficient coordinates. Take independent uniform values on the basis. The last block sum $t$ has density $f_p$. Given that sum, the one missing entry of each other block belongs to $[0,1]$ with probability $f_p(t)$ by convolution with the last uniform. These events are conditionally independent. Therefore $L|E(P)|=\int f_p^m$. The identity $(d+1)|E(P)|=|(P-P)^\circ|$ follows by integrating the available length of the constant term, as in [Lian–Xue](https://arxiv.org/pdf/2610.34396#page=2). Combining gives (1).

## 4. The gap

Write $R_{m,p}$ for (1). Clearly $R_{1,p}=1$, and $f_2$ is a tent with $\int f_2^m=2/(m+1)$, giving $R_{m,2}=1$. For $p\ge3$ use
$$
 \frac{R_{m+1,p}}{R_{m,p}}
 \le\frac{(m+1)(p-1)+1}{m(p-1)+1}\,\|f_p\|_\infty.             \tag{2}
$$
The norms $\|f_p\|_\infty$ and $\|f_p\|_2$ are nonincreasing in $p$ by convolution with a probability density. The values at the centre give $\|f_3\|_\infty=3/4$ and $\|f_4\|_\infty=2/3$. Thus for $p\ge4$ the ratio in (2) is less than one for $m\ge2$, and for $p=3$ it is less than one for $m\ge3$.

The small values needed are
$$
 \int f_3^2=11/20,\qquad \int f_3^3=12/35,\qquad
 \int f_4^2=151/315,\qquad \int f_5^2=15619/36288.
$$
For the squares use symmetry and the cube inclusion-exclusion formula
$$
 \int f_p^2=f_{2p}(p)=\frac{1}{(2p-1)!}
          \sum_{j=0}^{p-1}(-1)^j\binom{2p}j(p-j)^{2p-1}.
$$
For the cube, integrate $2\int_0^1(t^2/2)^3\,dt+2\int_0^{1/2}(3/4-t^2)^3\,dt$. This gives $R_{2,3}=11/12$, $R_{3,3}=4/5$, $R_{2,4}=151/180$. For $p\ge5$ use $R_{2,p}<2\int f_5^2<11/12$. This proves the theorem.


## 5. Restriction to arbitrary faces

Let $F'$ be any nonempty proper face. In each block write $h_j$ for its number of omitted vertices and $b_j=p-h_j$. Relabel so that $h_1\le\cdots\le h_m$. All prescribed data are independent because $F'$ is a simplex. For $m\ge2$ the optimal separate extension and the optimal simultaneous linear extension have the same cost
$$
      \lambda(F',P)=\lambda_{\rm lin}(F',P)
           =a:=\max\{1,\,2p/(h_1+h_2)-1\}.                      \tag{3}
$$
For $m=1$ both equal one. For a proof write $c_j$ for the sum of the prescribed values in the $j$th block. For unit data a common target sum $s$ must satisfy $|s-c_j|\le h_j a$ if the extension has norm at most $a$. By choosing opposite constant signs in the first two blocks one sees the necessity of (3).

For sufficiency let $r=(b_1-h_1 a)_+$. Use $s=(r/b_1)c_1$, with $s=0$ if $b_1=0$. The first block has $|s-c_1|\le b_1-r\le h_1a$. If $r>0$, for $j\ge2$ we have $r+b_j\le h_ja$ by (3). If $r=0$, the ordering of the omissions gives $b_j\le h_ja$ for every $j$. Give all missing vertices of block $j$ the common value $(s-c_j)/h_j$. This is a linear right inverse attaining (3). In particular for $m\ge2$ the worst cost is $p-1$, reached on every facet.

**Affine retractions.** The exact condition that $F'$ be an affine retract is $|V(F')|\le p$. Indeed a positive unital extension requires the common sum functional on the data to dominate the sum of evaluations in each block, by positivity of the missing entries. Its mass is $p$, so it must dominate the sum of all prescribed evaluations since these have disjoint supports. Conversely take that sum and add any positive functional of the remaining mass, then use the same missing-entry formula. This gives a positive unital extension, which on evaluation is an affine retraction to the simplex. Even for a cross-polytope, where every face has cost one, a triangular face fails the retraction test.

**Numerical index.** All these examples have $n(A(P))=1$. In the effect body an extreme array has at most one fractional entry in each block, by opposite perturbations within a block. If every block has such an entry, perturb all of them by the same signed amount. Otherwise the common sum is integral and no fractional entry can occur. Thus all extreme elements of the unit ball are sign-valued everywhere on vertices. Choosing a norm-maximizing extreme input for an operator and a vertex maximizing its output, signed evaluation gives the whole norm in the numerical radius. This separates the numerical index from unbounded extension costs within the simplicial two-level class.

## 6. Scope

The ratio bound concerns the local simplicial assumption of Section 1. It gives no positive constant for the relative deficit over arbitrary two-level polytopes. The proof uses known simplex combinatorics and cube section formulas. The local hypothesis, extremal ratio and joint cost formulas require separate priority review.


The affine evaluation model now has Lean proofs of the [block structure](../Lean/WinterSimplexStar.lean), [common-sum rule and facets](../Lean/WinterSimplexFacets.lean), [flag formula](../Lean/WinterSimplexCounts.lean), [face completion](../Lean/WinterStarCompletion.lean) and [both extension costs](../Lean/WinterStarExtension.lean). The condition on neighbors appears as `Cloud.SimplexStar`. The density argument and the $11/12$ bound are paper proofs.

For a finite generating set with redundant points allowed, [WinterStarModel](../Lean/WinterStarModel.lean) gives mutually inverse affine maps on the actual hulls, using the coordinate unit vectors and the negative block indicators. [WinterStarRetract](../Lean/WinterStarRetract.lean) proves the retraction test and [WinterStarIndex](../Lean/WinterStarIndex.lean) proves the assertion on the numerical index. Its rounding proof preserves every endpoint coordinate while rounding a common sum $t$ down to $\lfloor t\rfloor$ in each block. [WinterStarLattice](../Lean/WinterStarLattice.lean) proves that any integral array in $nE(P)$, $n\ge1$, splits into $n$ binary effects with each summand having common block sum in $\{\lfloor t/n\rfloor,\lceil t/n\rceil\}$, where $t$ denotes the common sum of the input array.
