# Individual and linear extensions from a simplex facet

Fix a two-level polytope \(P\) and a simplex facet \(F\) with vertices indexed by \(I\). Write \(d=|I|=\dim P\) and let \(H\) be the set of vertices outside \(F\). The case \(d=1\) is allowed. Write \(A(P)\) for the real affine functions on the affine span of \(P\), with the supremum norm on \(P\). Evaluation at the vertices identifies \(A(F)\) with \(\ell_\infty^I\).

Let \(\lambda\) denote the least uniform norm bound for extending the inputs in the unit ball of \(A(F)\) one at a time. Let \(\Lambda\) denote the least operator norm of a linear right inverse to restriction \(A(P)\to A(F)\). A right inverse is allowed to send the constant one to a function taking negative values outside \(F\).

## Two exact formulas

Write \(g\) for the affine height, zero on \(F\) and one on \(H\). Choose binary affine lifts \(r_i\) of the barycentric coordinates of \(F\). They exist because the facet opposite \(i\) in \(F\) is the intersection of \(F\) with an ambient facet. Its normalized slack gives the required lift. For a point facet use the constant one. Put
\[
   b(x)=(r_i(x))_{i\in I},\qquad B=\{b(x):x\in H\}\subseteq\{0,1\}^{I}.
\]
Every difference of lifts vanishes on \(F\) and is thus a multiple of \(g\). Changing lifts translates all the columns by the same vector. Their weights are constant since \(\sum_i r_i=1\) on \(F\). Let \(D=\max_{x,y\in H}\|b(x)-b(y)\|_1\) and \(R=\min_{c\in\mathbb R^I}\max_{x\in H}\|b(x)-c\|_1\). Clipping \(c\) coordinatewise to \([0,1]\) never increases the objective, so the minimum exists.

**Proposition.** The two costs are
\[
   \boxed{\lambda=\max(1,D/2),\qquad\Lambda=\max(1,R).}
\]

Indeed an input \(u=(u_i)\) has extensions precisely of the form
\(\sum_i u_i r_i-tg\). For each single input we may choose \(t\) to center the interval of values on \(H\). Its length is
\[
   \max_{x,y\in H} \langle u,b(x)-b(y)\rangle .
\]
The largest length for \(\|u\|_\infty\le1\) is \(D\), attained by the signs of the differences in a maximizing pair. This proves the first formula. For a linear right inverse the scalar \(t\) is a linear functional on \(\mathbb R^I\), hence equals \(\langle c,u\rangle\) for a single vector \(c\). Conversely every \(c\) gives a linear right inverse. At \(x\in H\) the resulting functional is represented by \(b(x)-c\) and has norm \(\|b(x)-c\|_1\). Evaluation at a bottom vertex has norm one. Taking the maximum and minimizing over \(c\) proves the second formula.

In particular the common column weight \(w\) gives \(\Lambda\le\max(1,\min(w,d-w))\) by using the zero and one centers. Thus the upper bound \(\max(1,\lfloor d/2\rfloor)\) also holds for linear extension from simplex facets. The argument does not address linear extensions from arbitrary faces.

## A common extremal configuration

**Theorem.** If \(d=2k\ge4\), then
\[
    \Lambda=k \quad\Longleftrightarrow\quad
    \lambda=k \quad\Longleftrightarrow\quad
    b(x)+b(y)=\mathbf1\ \text{ for some }x,y\in H .
\]

The second equivalence follows from the diameter formula. A complementary pair forces the radius to be at least \(k\), and the center \(\mathbf1/2\) always gives the reverse inequality. It remains to prove a strict improvement for the linear bound when no pair is complementary. The only case requiring proof is \(w=k\).

For \(x\in H\) consider the affine point
\[
   p_x=x+\sum_{i\in I}(1-2r_i(x))\,i ,
\]
where \(i\) now denotes the corresponding vertex. The coefficients in the sum add to zero. Thus \(g(p_x)=1\) and \(r_i(p_x)=1-r_i(x)\) for all \(i\). If \(p_x\) belonged to \(P\), its convex representation would use only vertices of \(H\) having this complementary column, which is impossible.

Pick a normalized facet slack \(u\) with \(u(p_x)<0\). It is binary on the vertices, so the affine expression for \(p_x\) implies \(u(p_x)\le-1\). Use the binary vector \(c_x=(u(i))_{i\in I}\) as a center. Since \(u-\sum_i u(i)r_i\) is constant on \(H\), direct expansion gives, for every \(z\in H\),
\[
\begin{aligned}
 \|b(z)-c_x\|_1
 &= k+\sum_i u(i)-2\sum_i u(i)r_i(z)\\
 &= k+u(p_x)+u(x)-2u(z).
\end{aligned}
\]
This is at most \(k\) everywhere and at most \(k-1\) at \(z=x\). By convexity the average of these centers has radius at most \(k-1/|H|\). This proves strictness. The proof uses the fact that the columns belong to an actual two-level polytope. A generic collection of fixed-weight binary vectors need not have the same implication.

For example take the four words \(000,011,101,110\) and append to each its bitwise complement. The resulting words have weight three and pairwise distance four. Their centroid is \(\mathbf1/2\), and their average distance to any point of the unit cube is three. Hence \(R=3>D/2\). The theorem rules out this set of words as the columns of a two-level polytope with a simplex facet.

## A strict separation on actual two-level polytopes

Take a finite nonempty graph \(G\) with \(n\) vertices for which the stable-set polytope is described by nonnegativity and clique inequalities. This hypothesis holds for perfect graphs. In \(\mathbb R^n\times\mathbb R^n\), with coordinates \((a,z)\), take the convex hull \(P_G\) of the points
\[
   (e_i,0),\ (e_i,e_i)\quad (1\le i\le n),\qquad
   (0,\mathbf1_U)\quad(U\text{ a stable set of }G).
\]
All listed points are distinct binary vectors and thus vertices. The body contains the origin and all the coordinate unit vectors. Its bottom facet \(F\), given by \(\sum a_i=1\), is a simplex with \(2n\) vertices. Indeed the two vertices above each \(e_i\) differ by \((0,e_i)\), and the first \(n\) vertices \((e_i,0)\) span an affine space of dimension \(n-1\).

**Verification of two-levelness.** The exact inequalities are \(a,z\ge0\) and
\[
      \sum_{i\in C} z_i+\sum_{i\notin C}a_i\le1
          \qquad(C\text{ a clique, including }\varnothing).
\]
Their slacks are binary on every displayed vertex. Conversely put \(h=1-\sum a_i\) and \(v_i=(z_i-a_i)_+\). Then \(h\ge0\). Applying the inequality for the subclique of \(C\) on which \(z_i>a_i\) shows \(\sum_{i\in C}v_i\le h\). If \(h>0\), use total mass \(h\) on top according to a mixture of stable sets with marginals \(v/h\). For \(h=0\) all \(v_i\) vanish. On the bottom use mass \(z_i-v_i\) at \((e_i,e_i)\) and the rest of \(a_i\) at \((e_i,0)\). This gives the required convex combination. Since every facet of a full-dimensional polytope is represented in any finite halfspace description, this proves the claim.

Binary lifts are \(z_i\) and \(h+a_i-z_i\). The top columns are precisely \((\mathbf1_U,\mathbf1-\mathbf1_U)\). In particular the following quantities are computed at the **specified simplex facet**.
\[
\begin{aligned}
 \lambda(F,P_G)&=\alpha_2(G)
    =\max\{|X|:G[X]\text{ is bipartite}\},\\
 \Lambda(F,P_G)&=\max\left\{\sum_i t_i:0\le t_i\le1,\quad
                     \sum_{i\in C}t_i\le 2\ \text{for every clique }C\right\}.
\end{aligned}
\]
For the first identity observe that a symmetric difference of two stable sets is bipartite, and every induced bipartite vertex set is the symmetric difference of its two color classes. The distance between the doubled columns is twice that cardinality.

For the second identity, clip centers to the cube. On this cube the distance to any fixed binary vector is affine in the center. The finite minimax theorem therefore gives the radius as the maximum over probability distributions on stable sets of
\[
       2\sum_i \min(p_i,1-p_i), \qquad p_i=\Pr(i\in U).
\]
Indeed for fixed distribution the best center acts independently on each coordinate. The admissible \(p\) form the stable-set polytope. It is downward closed, by independently discarding chosen elements, so replacing \(p_i\) by \(\min(p_i,1/2)\) cannot decrease the objective and preserves feasibility. Set \(t=2p\) and apply the assumed clique description. The empty graph on one vertex already gives a value of one, so the lower cutoff in the radius formula is automatic.

**A 12-dimensional example.** Let \(G\) be the 3-sun. It has a clique \(x_1,x_2,x_3\), an independent triple \(y_1,y_2,y_3\), and the edges \(x_i y_j\) for \(i\ne j\). For this graph the clique description can be checked directly. Select at most one \(x_i\) with its prescribed marginal. The probability of selecting no neighbor of \(y_j\) is \(1-\sum_{i\ne j}p_{x_i}\ge p_{y_j}\). Conditionally on that event include \(y_j\) with the required conditional probability, taking zero for a null event. This realizes the proposed marginals.

The largest bipartite induced subgraph has size four. With one clique vertex all three independent vertices fit. With two clique vertices their common neighbor must be omitted. The relaxation has value \(9/2\), attained at \(t_{x_i}=1/2,\ t_{y_i}=1\). Summing the three clique inequalities involving a \(y_i\) gives \(2\sum t_{x_i}+\sum t_{y_i}\le6\), and \(\sum t_{y_i}\le3\) completes the upper bound. Thus
\[
               \lambda(F,P_G)=4,\qquad \Lambda(F,P_G)=9/2 .
\]
The strict gap is between extensions on a single facet of a single two-level polytope. Taking \(q\) disjoint copies of the graph makes both optima additive, giving \(4q\) and \(9q/2\) in dimension \(12q\).

## Larger ratios

Choose an even integer \(m\ge4\). Start with a clique of \(m\) types. Add one independent vertex for each \(m/2\)-subset of the types, adjacent to precisely the types in that subset. Replace each type by \(w=\binom{m-2}{m/2-2}\) independent twins, with all edges between different types. Write \(N=\binom{m}{m/2}\). This graph has the required clique description. Indeed take the maximum marginal \(p_i\) among the twins of each type. The clique constraints imply \(\sum_i p_i\le1\). Choose at most one type with those probabilities and thin its twins to meet their prescribed marginals. The independent vertices can be included on the events where no neighboring type was chosen, using the clique constraints for their neighborhoods.

A bipartite induced subgraph uses at most two types. One type allows all \(N\) independent vertices. Two types lose their \(w\) common neighbors. All other independent vertices then have neighbors in at most one selected type, so \(N+w\) is exact. The relaxation has value \(N+2w\) by taking value \(2/m\) on each twin and one on each independent vertex. The upper bound follows by summing the type maxima, which total at most two. Hence
\[
       \frac{\Lambda}{\lambda}=\frac{N+2w}{N+w}\longrightarrow\frac65 .
\]
An elementary bound for this graph encoding is \(4/3\). Sample two independent stable sets from a distribution with marginals \(p=t/2\) for an optimal fractional vector. Their union is bipartite and its expected size is \(\sum_i(2p_i-p_i^2)\ge(3/2)\sum_i p_i=3\Lambda/4\). See [the graph rounding note](Coloring.md) for stronger bounds.

## Relation to earlier work

The graph relaxation and examples have classical antecedents. [Ding, Zang and Zhao, *On Box-Perfect Graphs*, pp. 1–3](https://arxiv.org/pdf/1608.04572#page=2) record Lovász's \(q\)-perfectness framework, the 3-sun obstruction for \(q=2\), and Cameron's characterization via vertex duplication. For box-perfect graphs the displayed clique relaxation is integral. Indeed impose the upper bounds \(1/2\) on the stable-set system and double the right hand side. Total dual integrality is preserved by uniform scaling of the right hand side, which leaves the dual optimizers unchanged, and the new right hand side is integral. The two extension costs therefore agree for this class. The 3-sun obstruction as a graph-theoretic fact has prior art. The extension calculation identifies the two costs with its integer and fractional optimization problems. The integer clique-cover quantity in the definition of \(q\)-perfectness and the fractional maximum displayed here should be distinguished.

The continuous-center radius for binary strings is a classical relaxation of the closest-string problem. See [Mazumdar et al., Theorem 6](https://mazumdar.ucsd.edu/papers/radius_isit.pdf#page=3). The maximum two-colorable induced subgraph objective is established in graph optimization. For perfect graphs see [DeHaan and Friggstad, Theorem 3](https://arxiv.org/pdf/2406.18835#page=14). In the encoding by the graph \(G\), the first extension constant therefore inherits their approximation hardness. This is a succinct representation. The vertex list and the full inequality list above can be exponentially large.

The marginal argument uses arbitrary distributions on stable sets. The stable-set polytope is also the marginal polytope of the hard-core model, as in [Bresler, Gamarnik and Shah](https://arxiv.org/pdf/1409.3836#page=3). A positive finite-parameter Gibbs distribution is unnecessary. Optimal marginals may be on the boundary. No priority claim is made for the minimax identity, the graph relaxation or the sampling bound.

## Formal scope

[WinterHamming](../Lean/WinterHamming.lean) constructs the binary barycentric lifts and proves the first formula for each real threshold. [WinterSimultaneous](../Lean/WinterSimultaneous.lean) defines linear right inverses on all vertex data of the simplex and proves the second formula in the same threshold form. [WinterLinearExtreme](../Lean/WinterLinearExtreme.lean) proves the common extremal criterion. It uses [WinterCartesian](../Lean/WinterCartesian.lean) to realize any normalized evaluation taking binary values on every binary affine coordinate. Its averaging argument formalizes strict improvement.

[WinterSunGap](../Lean/WinterSunGap.lean) proves **Winter.Sun.separation** for the concrete 12-dimensional example. Its coordinates are the binary barycentric lifts \((z_i,h+a_i-z_i)_i\). This affine change is invertible, since the sum of the twelve new coordinates is \(1+5h\), and each pair sums to \(h+a_i\). [WinterSunHull](../Lean/WinterSunHull.lean) takes the actual hull of the twelve unit vectors and fourteen columns, identifies all the vertices and verifies the specified facet. [WinterSunSlack](../Lean/WinterSunSlack.lean) and [WinterSunTwoLevel](../Lean/WinterSunTwoLevel.lean) prove two-levelness by finding a binary supporting row for each facet. [WinterSunColumns](../Lean/WinterSunColumns.lean) proves diameter eight and radius \(9/2\) exactly. A radius certificate uses the four stable sets consisting of all three leaves or one core vertex and its mate, each with probability \(1/4\). A center realizing the upper bound puts zero on core coordinates, \(1/4\) on leaf coordinates and complementary values on their paired coordinates.

The explicit fraction \(1/|H|\), the general graph construction and the asymptotic examples remain paper results. The issue of priority for the extremal implication and graph realization is separate.
