# Rounding the maximum weight k-colorable subgraph relaxation in perfect graphs

*Research draft, 15 December 2026. The finite rounding proof is [verified in Lean](../Lean/WinterColorRound.lean). The implementation in polynomial time uses classical algorithmic results. Priority is under review.*

## 1. The question and a six-candidate algorithm

For a finite perfect graph $G=(V,E)$ with nonnegative rational vertex weights $w$, let $\alpha_k(G,w)$ be the maximum weight of an induced subgraph colorable with $k$ colors. We may assume $1\le k\le |V|$, since larger budgets are trivial. Consider the relaxation
$$
   L_k=\max\{w\cdot x: 0\le x_i\le1,\quad x(C)\le k
               \text{ for every clique } C\}.
$$

**Theorem.** A deterministic polynomial-time algorithm returns a $k$-colorable vertex set of weight at least $(13/20)L_k$. In particular $L_k/\alpha_k\le20/13$ when the denominator is positive. This gives a constant strictly greater than $1-1/e$ in the question at the end of [DeHaan and Friggstad, Section 5](https://arxiv.org/pdf/2406.18835#page=14). The stronger target of about $0.704$ mentioned there for a minimum sum coloring application remains open in this argument.

Take an optimal $x$. Run the following two procedures and return the heaviest of their six candidates.

1. Starting with all vertices uncovered, for $n=k-1,k-2,\ldots,0$, choose a stable set maximizing the sum of $w_i(1-x_i/k)^n$ over uncovered vertices in it. Mark those vertices covered. Return the union of the $k$ stable sets. Use the value one for a zeroth power.
2. For each $j=10,11,12,13,14$, optimally color the subgraph on $\{i:x_i\ge j/15\}$. Retain its $k$ heaviest color classes, or all of them if there are fewer.

The algorithm uses the perfect graph stable-set polytope theorem and [Grötschel, Lovász and Schrijver, *Polynomial algorithms for perfect graphs*](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1984b.pdf). An optimal $x$ can be found by rational linear optimization with separation by a maximum weight clique. Stable sets and optimal colorings are computable in polynomial time on the induced perfect graphs. The modified weights have polynomial bit length, since the exponents are at most $|V|$ and the LP has a rational optimal vertex of polynomial bit length. There are no transcendental operations in the algorithm.

## 2. Proof

For every nonnegative objective $a$ there is a stable set $A$ with
$$
  \sum_{i\in A}a_i \ge k^{-1}\sum_i a_i x_i.                   \tag{1}
$$
Indeed $x/k$ belongs to the stable-set polytope, or one may define the relaxation directly by (1). In the latter formulation the clique constraints follow by testing clique indicators. Conversely a union of at most $k$ stable sets satisfies (1) with its indicator by averaging, including empty sets if needed.

With $r_i=1-x_i/k$, the first procedure run for $n$ steps from a residual weight vector $w$ gains at least $\sum_i w_i(1-r_i^n)$. The case $n=0$ is immediate. For $n+1$ steps select $A$ using weights $a_i=w_i r_i^n$. Put zero weight on $A$ and apply the induction hypothesis to the rest. The total is at least
$$
    \sum_i w_i(1-r_i^n)+\sum_{i\in A}w_i r_i^n
     \ge \sum_i w_i(1-r_i^{n+1}).
$$
Thus the first candidate has weight at least $\sum_i w_i(1-e^{-x_i})$.

At threshold $t=j/15$ any clique in the selected subset has size at most $\lfloor k/t\rfloor$. Perfection gives that many colors. Taking the $k$ heaviest classes recovers at least a fraction $t$ of the weight. Hence the corresponding candidate has weight at least $\sum_i w_i b_t(x_i)$ where $b_t(x)=t\,\mathbf 1_{x\ge t}$.

For $0\le x\le1$ we have the elementary inequality
$$
 6500x \le 8910(1-e^{-x})+
    210b_{10/15}(x)+215b_{11/15}(x)+220b_{12/15}(x)
       +222b_{13/15}(x)+223b_{14/15}(x).                      \tag{2}
$$
Between jumps the right side minus the left is concave, so check zero and the left limits at $j/15$ for $10\le j\le15$. Respective upper bounds on $10^4e^{-j/15}$ are $5135,4804,4494,4204,3933,3679$. Each follows by using the terms of degrees zero through seven of the exponential series at $j/15$ and taking reciprocals. The certificate is [WinterColorEstimate](../Lean/WinterColorEstimate.lean). Multiply by $w_i$, sum, and use that the six coefficients total $10000$. This proves the theorem.

The proof works with any feasible vector. [WinterColorGraph](../Lean/WinterColorGraph.lean) defines perfection through covers by stable sets of each induced subgraph and proves the threshold estimate from (1). [WinterColorRound](../Lean/WinterColorRound.lean) proves integral feasibility, the deterministic recurrence and the full estimate **Feasible.round**. The Lean statements establish existence and the inequalities. They do not formalize the ellipsoid algorithm, the perfect graph polytope theorem or computational complexity.

## 3. A stronger estimate for two colors

In the graph construction of [the extension note](Simultaneous.md) the integer and fractional objectives at $k=2$ correspond to separate and simultaneous affine extension on the same simplex facet. For perfect graphs
$$
                       \alpha_2\ge(31/40)L_2.                  \tag{3}
$$
Keep the first procedure with its sharper pointwise bound $x-x^2/4$. For the second candidate include all vertices with $x>8/9$, and two heaviest colors out of a three-coloring of the vertices with $5/9<x\le8/9$. Such a coloring exists by the clique bound. No triangle on the selected vertices can meet the high group, since $8/9+2(5/9)=2$ and the lower cutoffs are strict. The selected graph is perfect and triangle-free, hence bipartite.

Use weights $9/10$ and $1/10$ for these two candidates. After division by $x>0$ the pointwise lower bound is
$$
 \frac9{10}(1-x/4)+\frac1{10x}
 \begin{cases}
  0& x\le5/9,\\
  2/3&5/9<x\le8/9,\\
  1&8/9<x.
 \end{cases}
$$
It decreases on each interval. Its value at every right endpoint is $31/40$. This proves (3).

## 4. Exact supremum for weighted split graphs

Here is a bound valid for every $k\ge2$ on split graphs. Let $c_k=(1-1/k)^k$. Then
$$
    \sup_{G,w}\frac{L_k(G,w)}{\alpha_k(G,w)}
       =\frac{1+kc_k}{1+(k-1)c_k},                            \tag{4}
$$
where the supremum runs over weighted split graphs with positive optimum. For $k=2$ this is $6/5$. Integer weights may be encoded by independent twins as in the extension note. The bound then also applies to those graphs with the specified twin classes.

Partition the vertices into a clique and an independent set. Add $k$ weight-zero dummy clique vertices having no neighbors in the independent set. We may complete the fractional values $t_i$ on the clique to sum to $k$. Write $A$ for the fractional weight on the clique, $B$ for the total independent weight and $u_j$ for the sum of $t_i$ on the neighbors of an independent vertex $j$. The optimum is
$$
 L_k=A+B-D,\qquad D=\sum_j w_j(u_j-k+1)_+.
$$
This follows by taking every independent coordinate at its upper limit. Selecting the $k-1$ heaviest clique vertices and all independent vertices gives a first lower bound $B+(1-1/k)A$.

There is a random $k$-subset $S$ of the clique with inclusion probabilities $t_i$ and
$$
    \Pr(S\subseteq N)\le \left(\sum_{i\in N}t_i/k\right)^k
$$
for every subset $N$. This is a standard projection determinantal design, as in [Loonis and Mary, Section 5](https://arxiv.org/pdf/1510.06618#page=14). For completeness, Schur–Horn applied to $k$ ones and the remaining zeros supplies a matrix $U$ with $k$ orthonormal columns and row squared norms $t_i$. Use probabilities $\det(U_S)^2$ on subsets of size $k$. By Cauchy–Binet the probability of inclusion in $N$ equals $\det(U_N^\top U_N)$, bounded by the arithmetic mean of the eigenvalues raised to $k$. Taking $N$ to omit a single row and using the rank-one determinant identity gives the claimed marginals.

Select $S$ and all independent vertices whose neighborhoods do not contain $S$. This is $k$-colorable by giving each such vertex the color of any nonneighbor in $S$. Since $(u/k)^k\le c_k+(u-k+1)_+$ for $0\le u\le k$ by its derivative bound, the expected weight is at least $L_k-c_k B$. The first lower bound is at least $B/k+(1-1/k)L_k$. Balancing the two bounds proves the upper estimate in (4).

For sharpness take a clique of size $m$ divisible by $k$, with $m$ arbitrarily large. Use one independent vertex of weight one per $h$-subset of the clique, adjacent exactly to that subset, where $h=m(k-1)/k$. Write $N=\binom mh$ and give each clique vertex weight $W=\binom{m-k}{h-k}$. The fractional values $k/m$ on the clique allow all independent vertices, so $L_k=N+kW$. Taking $k-1$ clique vertices gives $N+(k-1)W$, and taking $k$ loses exactly $W$ independent vertices. Thus $\alpha_k=N+(k-1)W$. As $m$ grows, $W/N\to c_k$. This completes (4).

## 5. Scope

Sections 3 and 4 are paper proofs. The maximum coverage viewpoint, color selection, determinantal sampling and graph LP all have precedents. The priority questions are the uniform improvement for perfect graphs, the constants for the graph realization of affine extension, and (4). The search to date does not establish priority. An approximation guarantee against this LP is distinct from the best possible polynomial-time guarantee against the integral optimum alone.
