# Recognizing free sums from one facet

*Research draft, 15 December 2026. Theorems on cuts, uniqueness and extension constants have Lean proofs for finite affine value spaces. See the end for their precise scope.*

## 1. The local test

Let $Q$ be a real two-level polytope, $F$ any facet, and $H$ the vertices outside $F$. Form a graph on $H$ by joining distinct vertices whenever both belong to some facet $G$ adjacent to $F$. Only the incidences at $F$ and at these neighbors are needed.

**Theorem.** For any nonempty proper $C\subset H$, the following are equivalent.

* There is no edge from $C$ to $H\setminus C$.
* $Q$ is a free sum of two polytopes, with the first summand having exactly $C$ as its vertices outside $F$.

The ordered bipartition and the gluing point in the second assertion are unique. Thus if this graph is disconnected for one facet it is disconnected for every facet. In this event there is a single integer $r\ge2$ such that every normalized facet slack has value $1/r$ at the gluing point. That point is a special simplex barycenter. The individual and linear affine extension costs of **every** facet equal $r-1$.

No sharpness assumption on any face is required. The free sum uses complementary direction spaces and the common point must be interior relative to each factor. For example a polygonal bipyramid over a square can have $r=2$, so a disconnected graph need not indicate failure of norm-preserving extension.

## 2. Recovering the two parts

Denote the height of $F$ by $h$ and the normalized lift of each facet slack $s$ of $F$ through the other incident facet by $g_s$. For $Z_s=\{x\in H:g_s(x)=0\}$ the graph is the union of the cliques on $Z_s$. A nontrivial cut forces $\dim F\ge1$.

Color the rows for which $Z_s\subset C$ red and the others blue. Each $Z_s$ is nonempty. By [the overlap and connectivity lemmas](HighCost.md), all rows positive at any bottom vertex have the same color. Let $B_0$ be the red vertices in $F$. Then projection $M$ onto these coordinates preserves the affine functions on $F$, since it preserves the red rows and kills the blue ones. Set $B=B_0\cup C$ and $D=V(Q)\setminus B$.

For $f\in A(F)$ let $D_{xy} f=\widetilde f(x)-\widetilde f(y)$ for $x,y\in H$, independent of prolongation. Fix $a\in C$ and $b\in H\setminus C$ and put
$$
 t(u)=u(a)+D_{ba} M(u|_F),\qquad
 p_z =D_{ba}M +D_{az}.
$$
Thus $t(u)=u(z)+p_z(u|_F)$ for all $z\in H$. On red rows $g_s(b)=1$, and on blue rows $g_s(a)=1$. In both cases $t(g_s)=1$. Also $t(h)=1$. Consequently
$$
 p_z(s)=1-g_s(z),\qquad
 p_z M=\mathbf 1_C(z)\,p_z.
$$
The $p_z$ are positive since the rows generate the positive cone. Furthermore $\sum_{z\in H}p_z\ge\operatorname{ev}_i$ for every bottom vertex $i$, by checking on the rows. This implies that $t$ is strictly positive on every nonzero nonnegative affine function.

For any $u$ with $t(u)=0$, prolong $M(u|_F)$ to $w$ and replace $w$ by $w-t(w)h$. The corrected function is in the kernel of $t$ and its top values are $-p_z M(u|_F)=\mathbf 1_C(z)u(z)$. We have shown that the kernel of $t$ is closed under restriction to $B$ with zeros elsewhere. The complementary projection also preserves it.

## 3. Why this gives the free sum and its uniqueness

View $c=t/t(1)$ as a point of the affine hull via the evaluation embedding. Affine functions vanishing at $c$ split independently over $B$ and $D$. In particular $c$ is interior to each block. Otherwise there would be an affine function zero at $c$, nonnegative on that block and strictly positive somewhere there. Its zero extension would contradict strict positivity. This also shows that any two affine functions agreeing on one block have equal value at $c$. The spaces spanned by the differences $v-c$ in the two blocks are complementary, by duality with the two coordinate projections. This is precisely a free sum.

Conversely, a facet of a free sum is the join of a facet in each factor. The other facet through a ridge changes only one of the two choices, hence cannot contain two omitted vertices in opposite blocks. Moreover for $i\in F$ and $z\in H$, if $g_s(i)=1$ and $g_s(z)=0$, then both $i$ and $z$ belong to the block whose choice changed. Every bottom vertex occurs in a positive support. Thus its block is recovered by the coloring rule. This proves uniqueness of the partition.

To recover the center, any two facets can be mixed by taking the first choice in one summand and the second in the other. Two normalized slacks whose facets make the same choice on one block agree there by binarity, so have the same value at the center. Mixing makes this value common to all rows. The rows span $A(Q)$, and evaluation on one fixes the scaling, so the common point and value are unique. The special simplex and extension statements follow from [the slack criterion and disjointness argument](HighCost.md). In fact every partition into two nonempty groups of graph components determines such a free sum. Using the singleton groups gives simultaneous complementary projections centered at the same point. Thus the components count the finest factors, independently of the facet chosen.

## 4. Verification and context

* [RidgeCriterion](../Lean/WinterRidgeCriterion.lean) proves the biconditional for a specified cut, [RidgeRecovery](../Lean/WinterRidgeRecovery.lean) the recovery, uniqueness, propagation and both optimal costs. [RidgeGlue](../Lean/WinterRidgeGlue.lean) uses strict positivity and affineness of the patched function. [Glued](../Lean/WinterGlued.lean) states the free sum condition by its affine dual property.
* [HighCost](../Lean/WinterHighCost.lean) and [SharpBlocks](../Lean/WinterSharpBlocks.lean) apply the test to actual finite hulls at a first failure of cost above two. The graph uses only incidences. Computational complexity estimates and a separate count of the finest factors are outside these Lean statements.
* Slack-matrix product recognition is prior work, including [Aprile et al.](https://arxiv.org/abs/2106.12829). The specific local criterion, uniqueness and cost consequences require continuing priority review. No precedence claim is made.
