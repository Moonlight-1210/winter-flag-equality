# Audit of the two-block exception in Lemma 4

The two-block exception is impossible under range-preserving extension from exposed faces. Both classes can vary in the same block under the width and integrality tests alone. The uniform obstruction below resolves the case of a point second block as well as that of a positive-dimensional one. It removes the use of Lemmas 1 and 2, the minimal-counterexample hypothesis and all facet-dimension tests from this step. The notation follows Section 4 of **WinterComplete.md**.

## Replacement for the exceptional case of Lemma 4

Assume both classes vary only in block 1. Write
\[
 x-y=\delta_{r(x,y)}-\delta_q\qquad(x\in X,\ y\in Y).
\]
The point \(q\) is fixed since the second block is constant on each class. Choose binary effects \(a,b\) on \(F_1\) detecting variation in \(Y,X\), respectively. They exist since binary effects separate directions. Then
\[
 a(r(x,y))=A_y,\qquad b(r(x,y))=B_x,
\]
where both functions take both values \(0,1\). Indeed, each expression is the sum of a term in \(x\) and a term in \(y\), and variation in the designated variable already has width one. Fix \(x_i,y_i\) with \(B_{x_i}=A_{y_i}=i\), and write \(r_{ij}=r(x_i,y_j)\).

Define two affine functions by the table

| function | \(F_1\) | \(F_2\) | \(x\in X\) | \(y\in Y\) |
|---|---:|---:|---:|---:|
| \(h\) | \(a\) | \(0\) | \(1\) | \(1-A_y\) |
| \(g\) | \(b\) | \(1\) | \(B_x-1\) | \(0\) |

The prescribed top differences agree with the bottom linear parts on every \(x-y\). Subtraction gives agreement within each class. A height multiple thus gives the indicated values. The set \(Z=\{h=0\}\cap P\) is an exposed face, and \(g|_Z\) takes values in \([0,1]\). Yet the affine relation
\[
          r_{11}-x_0=r_{10}-r_{00}+q-y_1                       \tag{1}
\]
has all four points on its right in \(Z\). Here \(r_{ij}\) and \(q\) are bottom vertices and \(x_i,y_i\) are top vertices. Indeed \(r_{11}-q=x_1-y_1\) and \(r_{10}-r_{00}=x_1-x_0\). Every affine extension of \(g|_Z\) must therefore have difference \(1-0+1-0=2\) on the left, which is impossible for an effect. This proves Lemma 4. \(\square\)

## Exact size of the obstruction

In any polytope with the displayed configuration, put \(e=2g|_Z-1\). The sup norm of \(e\) is one, and the least sup norm among all its affine extensions is exactly **two**. Equation (1) forces a difference of four. The affine function \(2g-1+h\) attains the lower bound by inspection of the four columns. Likewise
\[
 \inf_{u\in E(P)}\|u|_Z-g|_Z\|_\infty=\tfrac14.
\]
An error at most \(\varepsilon\) leaves a difference at least \(2-4\varepsilon\) on the right side of (1). For the matching upper bound take \(u=\tfrac12+\tfrac14(2g-1+h)\). These are exact assertions for the indicated test functions. They give lower bounds for the corresponding worst-case extension costs.

## Counterexample to a weaker argument

Take coordinates \((u,v,z,t)\), with bottom vertices
\[
  r_{ij}=(i,j,0,0),\qquad q=(0,0,1,0),
\]
and top vertices \(x_i=(i,0,0,1)\), \(y_j=(0,-j,1,1)\), where \(i,j\in\{0,1\}\). This realizes the exceptional pattern with \(F_1\) a square and \(F_2\) a point. All nine points are vertices since both layers are exposed and consist of the vertices of a square pyramid and a tetrahedron. Across the classes, \(x_i-y_j=r_{ij}-q\). Within each class all differences are bottom differences as well. Consequently every width test and every binary-effect integrality test used in Lemma 3 holds. The facet \(z=0\) is a triangular prism. Taking \(h=v+t,\ g=u+z-t\) gives the obstruction (1), so the example fails extension and does not disprove the proposed equality classification. A direct extremal-pair witness is \(2u+v+2z-t\), whose values on the facet \(h=0\) lie in \([0,2]\) while the global extremes are \(-1,3\).

## Checks on the original proof

* For three or more classes, comparisons using a third class fix the off-class coordinates. For two classes, if one is a singleton it can be assigned either block. If both vary in different blocks their orientations determine the common sign. The remaining case is exactly the one treated above.
* In the previous nonpoint argument the codimension count is correct. The two bottom zero conditions are imposed in separate nonempty factors. A cross-class top difference on which the second slack is nonzero lies outside the direction space of these bottom zeros. Together with height this supplies the two required dimensions. A second vertex in the support of a normalized slack exists because a singleton positive support splits off a point.
* In the previous point argument, the width decrease is immediate already on \(a\), which is constant on \(X\). The use of a nontrivial product facet there required the earlier geometric lemmas. The replacement makes that dependence unnecessary.

## Machine-checked version

**WinterDouble.lean** proves a variant that does not assume the evaluation identification in Lemma 3. In the cloud, \(m\) is the first block mass, so \(a,b\) vanish wherever \(m=0\) on the bottom. Every cross difference has \(\Delta m=1\), and both bits of each chosen coordinate occur by **Data.positive_mass** and **both_bits**. The lifted nonnegative function \(h\) above defines an exposed subset. **Winter.Cloud.extend_exposed** first reduces extension on every such subset to the facet version.

Suppose \(u\) extends \(g|_Z\) as an effect. Write \(f=b+1-m\) on the bottom and \(d=u-f\), using any fixed affine lifts. On the bottom \(|d|\le a\le m\). Both \(m-(a\pm d)/2\) are effects there. Hence any top difference with \(\Delta m=1\) and \(\Delta a=0\) has \(\Delta d=0\), by the two width bounds. This is **Winter.Cloud.saturated**. Applying it to \(x_i-y_0\) gives \(u(x_i)-u(y_0)=i-1\). Thus \(u(x_1)=1\). But \(u-(1-m)\) is another bottom effect, and its difference on \(x_1-y_1\) is \(2\), since \(u(y_1)=0\). This is the contradiction in **Winter.Cloud.double_obstruction**.

**Winter.Cloud.Blocks.normal** applies this directly to **WinterJoin.lean**'s `B.data hc hr h` via **Data.classify**. Its hypotheses are the bottom block presentation, cover on the cloud, reachability of the current face, maximality of the given facet, two distinct indices and variation in every block. It requires none of the former geometric alternatives on a witness. **Winter.Cloud.Blocks.normal_vertices** then applies **WinterEvaluation.lean**. For this last step the homogeneous block generators are finite and nonempty, the displayed effects are at most one on the generators, the nonnegative coordinate inequalities describe the convex hull at mass one, and the recorded top coordinates are evaluations of the actual top points. **Presentation.separates** proves separation from this description. **Presentation.realize** identifies a normalized binary vector as a generator and an actual extreme point. The resulting translation and sign are common to all blocks and top points.

**WinterCross.lean** separately checks the older nonpoint construction of the auxiliary tests in Section 7. In particular **Data.Witness.second_mass** deduces that the common difference has mass one from variation and complements, a fact not recorded explicitly in the original witness. This file is independent of the shorter proof. The numerical extension cost above and the derivation of a block decomposition from an arbitrary minimal counterexample are not prerequisites for **Blocks.normal**.
