# Restriction of affine functions and equality in the flag bound

*Research draft for independent review, 15 December 2026. The main equivalence is proved in [WinterClassification](../Lean/WinterClassification.lean). The [verification inventory](Verification.md) describes the formal route. Some intermediate arguments in this draft are alternatives to the Lean proofs.*

## 1. Statement

For a nonempty real polytope \(P\) of intrinsic dimension \(d\), put
\[
 B_P=(P-P)^\circ,\qquad W(P)=(d!)^2|P|\,|B_P|.
\]
Polarity is in the parallel space, and volumes in a space and its dual use mutually dual coordinates. A point has both volumes one. Write \(\Phi(P)\) for the number of maximal chains of nonempty faces, including \(P\). All equivalences of polytopes below are affine. A Hanner polytope is built from segments by products and centrally symmetric free sums in complementary vector spaces. Write \(\mathcal H\) for their nonempty faces, including the full bodies.

For a polytope \(K\), let \(A(K)\) be its space of affine functions and \(E(K)\) the functions with values in \([0,1]\), called effects. Use \(\rho_F\) for restriction to a face \(F\). Give \(A(K)\) the volume element of the constant and the linear coefficients in orthonormal intrinsic coordinates.

**Theorem.** The following are equivalent.

1. \(W(P)=\Phi(P)\).
2. For every nonempty face \(F\) of \(P\), \(\rho_F E(P)=E(F)\).
3. \(P\in\mathcal H\).

The proposed equivalence of 1 and 3 is [Winter's Conjecture 3(ii)](https://arxiv.org/pdf/2610.09990). A centrally symmetric member of \(\mathcal H\) is a Hanner polytope in positive dimension, yielding part (i). The proof below includes an elementary induction for the symmetric branch.

## 2. An exact defect identity

For \(d>0\) one has
\[
 \boxed{\quad d |P|\,|B_P|=\sum_{F\text{ facet}} |F|\,|\rho_F E(P)|.\quad}       \tag{1}
\]
Here the last volume is \(d\)-dimensional. To see this, write \(f(x)=c+u(x)\). For each vertex \(v\) partition the width ball into cells
\[
 D_v=\{u\in B_P:u(v)=\min_{x\in P}u(x)\}.
\]
Ties are in finitely many proper hyperplanes. Identify \(D_v\) with the portion of \(E(P)\) where \(f(v)=0\) by \(u\mapsto u-u(v)\).

For a fixed facet \(F\), write \(p_F\) for the inward affine distance from its hyperplane and choose the origin in \(F\). Every extendible effect on \(F\) has an extension pinned to zero at a vertex off \(F\). Subtract the largest multiple of \(p_F\) preserving nonnegativity. This lower endpoint is unique because two extensions differ by a multiple of \(p_F\). In tangential and inward normal coordinates \(u=(y,s)\), the map from \(D_v\) to its restriction has coordinates
\[
        (y,s)\mapsto(-y(v_\parallel)-s\,p_F(v),y).
\]
For \(v\notin F\) its absolute determinant is \(p_F(v)\). The images cover \(\rho_FE(P)\) and overlap only on the images of ties, by uniqueness of the lower endpoint. Consequently
\[
 |\rho_FE(P)|=\sum_v p_F(v)|D_v|.
\]
Multiply by \(|F|\), use the pyramid identity \(\sum_F|F|p_F(v)=d|P|\) at every vertex and sum. This proves (1). It is a Cauchy projection computation in the affine function space. The dependence of this projected volume on a nonnegative direction is linear.

For a \(k\)-polytope \(Q\), integration in the constant coefficient gives
\[
 |E(Q)|=\int (1-w_Q(u))_+\,du=\frac{|B_Q|}{k+1},
 \qquad w_Q(u)=\max_Q u-\min_Q u .
\]
Indeed the sublevel of \(w_Q\) of radius \(t>0\) has volume \(t^k|B_Q|\). This includes \(k=0\). For positive dimension this particular effect-volume computation is equivalent under \(f\mapsto2f-1\) to [Lian and Xue, Lemma 2.1](https://arxiv.org/pdf/2610.34396#page=2), including the slicing method. We use it together with the restriction-image identity (1). Thus
\[
 \Delta(P):=\sum_F W(F)-W(P)
    =d((d-1)!)^2\sum_F |F|\,|E(F)\setminus\rho_F E(P)|.            \tag{2}
\]
Each summand is nonnegative. Both bodies are compact and convex, and \(E(F)\) has interior about the constant \(1/2\). A proper closed subset misses an interior neighborhood if it misses any point. Thus \(\Delta(P)=0\) exactly when every facet effect extends. Writing \(D(P)=\Phi(P)-W(P)\), we get \(D(P)=\Delta(P)+\sum_F D(F)\). The base is \(D(\mathrm{point})=0\). Induction and composition along chains give 1 iff 2. Call a polytope satisfying these conditions *sharp*. Sharpness passes to faces.

Here is the corresponding finite test. For each facet \(F\subset K\), every affine objective on \(K\) must attain its minimum or its maximum on \(F\). We call this *coverage*. Necessity follows on extending the range on \(F\) unchanged and comparing any other extension by a multiple of \(p_F\). Conversely, start with any affine extension of an effect and vary it by \(t p_F\). Lower bounds on \(t\) from off-facet vertices enforce nonnegativity, upper bounds enforce values at most one. If their intersection is empty, an intermediate parameter gives values strictly below zero and above one. That violates coverage. Constant functions cause no exception. Equivalently one may test only objectives with distinct vertex values by small perturbations. Sharpness is coverage on every positive-dimensional face.

## 3. Binary effects

**Lemma.** In a sharp polytope all extreme effects are binary on vertices and conversely. Every binary effect on any face has a binary extension.

For an extreme effect \(f\), the two level sets \(U=\{f=0\}\), \(V=\{f=1\}\) together affinely span the polytope. Otherwise perturb \(f\) in both directions by a small affine function vanishing on the two sets, using finiteness of the vertex set. Suppose \(0<f(v)=t<1\) at a vertex. Then both level sets are nonempty. A facet through \(v\) missing a point of each level set would force unique extension of the restriction of \(f\), by the sign of its slack. The restriction would be extreme, since any midpoint decomposition could be extended, contradicting extremality. Induction on dimension, starting at a point, rules this out. Hence each facet through \(v\) contains one entire level set.

In an affine expression for \(v\) from the two sets, the coefficients from \(V\) sum to \(t\). Thus \(v=(1-t)a+tb\) with \(a\in\operatorname{aff}U,\ b\in\operatorname{aff}V\). Every incident facet hyperplane contains both \(a,b\), since it contains one of them and \(v\). Their intersection is \(\{v\}\), impossible. A binary effect is extreme by pointwise extremality at every vertex. The fibre over a binary effect under restriction is a nonempty face of the effect polytope, hence has an extreme point. This proves the lemma.

In particular, each facet slack divided by its maximum is binary, since the facet and a maximizer affinely span. Every facet therefore gives a two-layer description
\[
       P=\operatorname{conv}((F,0),(A,1)),\qquad P_t=(1-t)F+tA.          \tag{3}
\]
We use parallel coordinates for \(F,A\), with independent translation of the upper layer allowed by shear. For all linear \(u\), \(w_A(u)\le w_F(u)\) by range-preserving extension. For every binary effect \(h\) on \(F\) and vertices \(x,y\) of \(A\),
\[
                        \dot h(x-y)\in\{-1,0,1\},                     \tag{4}
\]
where \(\dot h\) is the linear part. This follows by binary extension. Facet normals span the dual by boundedness. The affine facet slacks span all affine functions in positive dimension, since a positive combination of the distance slacks is the constant \(d|P|\), by the pyramid identity. For a point use the constant one.

## 4. Closure and the induction

The class \(\mathcal H\) is generated by points and Hanner polytopes under products and joins. Faces of products are products, and proper faces of a free sum are joins of proper faces with an empty factor allowed. Conversely, to realize a join, first make each factor a proper face of an ambient Hanner polytope by multiplying its ambient polytope by a segment. Take the free sum of the two ambient polytopes. Products are immediate.

All members of \(\mathcal H\) are sharp. For products, generic extrema project to extrema and facets come from individual factors. For joins, a facet contains one whole factor and a facet of the other, allowing the empty facet of a point. If both extrema lie in one factor use its coverage, and if they lie in different factors they cover every facet. Apply this to faces as well. For a symmetric free sum, generic extrema are opposite vertices in one summand and its covered facets give coverage of the full sum. Proper faces were handled by joins. This proves 3 implies 1.

We prove the necessity by simultaneous induction in dimension. At each dimension we first classify the centrally symmetric sharp polytopes, using only lower dimensions, then handle general ones. Points and segments start the induction. A nontrivial product has two positive-dimensional factors. A nontrivial join has two nonempty factors. A nontrivial product cannot be a nontrivial join since every product edge lies in a parallelogram face, whereas a cross edge of a join lies in no parallelogram face. A join of dimension at least two cannot have two disjoint facets. In \(Y*Z\) two facets containing the same factor meet, and disjoint facets of different types would require the omitted facets of both factors to be empty, giving a segment.

**Product slices.** If the bottom facet in (3) is a nontrivial product \(\prod_i F_i\), decompose it into positive-dimensional product-indecomposable factors. Every binary affine function on a product depends on at most one factor since any variation on one factor uses up width one. Restricting each facet slack to \(F\) shows that each inequality involves \(t\) and at most one factor. Thus
\[
  P_t=\prod_i ((1-t)F_i+tA_i),\qquad K_i=\operatorname{conv}((F_i,0),(A_i,1)), \tag{5}
\]
where \(A_i\) are the projections. Each \(K_i\) is equivalent to a proper face. In each other factor choose an objective uniquely maximizing on both layers and balance the sum of the layer maxima by a height term. The other coordinates of the resulting face interpolate linearly, giving the claimed equivalence. In particular \(K_i\) is sharp. If any \(K_i\) is a product, the indecomposability of its bottom facet forces the contributing proper facet in one product factor to be a point. That factor is a segment. Thus \(A_i\) is a translate of \(F_i\), and a shear splits off \(F_i\) in (5).

## 5. The centrally symmetric step without an external classification theorem

Let \(P=-P\) be sharp. Its polar is sharp by flag reversal and \(W(P)=2^{-d}(d!)^2 |P||P^\circ|\). For any facet \(F\) we have \(P=\operatorname{conv}(\pm F)\) by the binary slack and symmetry. If \(F\) is centrally symmetric the two layers are translates. The resulting prism is Hanner by induction on \(F\).

If \(F=Y*Z\), then its two parts have independent linear spans in the hyperplane coordinates where \(F\) has height one. Consequently \(P\) is the free sum of \(\operatorname{conv}(\pm Y)\) and \(\operatorname{conv}(\pm Z)\). Their polars are product factors of \(P^\circ\), hence equivalent to proper faces and sharp. Induction and closure of Hanner polytopes under polarity conclude this case.

The induction hypothesis \(F\in\mathcal H\) now leaves the product case (5). Center the layer coordinates so the two heights are \(\pm1\), and \(A_i=-F_i\). Each \(K_i\) is a centrally symmetric sharp proper-face model, hence Hanner. If one is a product then \(P\) is a product as above. Both factors are centrally symmetric by projection, sharp as faces and Hanner by induction.

Otherwise every \(K_i\) is a nontrivial free sum, and \(K_i^\circ\) a product of dimension at least three (a two-dimensional Hanner polytope is a parallelogram). Embed these polars in the dual space on their own coordinates and the common height coordinate \(h\). Taking polars in (5) gives
\[
                      P^\circ=\operatorname{conv}\bigcup_i K_i^\circ.
\]
The intersections of their ambient spaces are the common line \(\mathbb Rh\). The point \(h\) is a vertex of every \(K_i^\circ\) since the positive layer is a facet. In two different blocks choose a parallelogram face through \(h\) by taking one edge in each product factor. In the remaining blocks choose \(\{h\}\). Each choice can be exposed by an objective with maximum one, since zero is interior in that block. The objectives agree on the common line and therefore glue. The exposed face of \(P^\circ\) is the convex hull of the two parallelograms. Their direction spaces are independent since each is in the kernel of the exposing objective and intersects the common line trivially.

After translation by \(-h\) this face is the convex hull of two unit squares in complementary planes sharing the origin. It is \(\operatorname{STAB}(C_4)\), in squares with coordinate sets \(\{1,3\},\{2,4\}\). Its facet \(x_2+x_3=1\) contains the four affinely independent points \(e_2,e_3,e_2+e_4,e_1+e_3\). The objective \(x_1-x_4+(x_2-x_3)/2\) takes values between \(-1/2\) and \(1/2\) there and takes \(-1,1\) at \(e_4,e_1\). This contradicts coverage. It completes the central step using only product slices and the earlier induction hypotheses.


## 6. Eliminating product and centrally symmetric facets

Let \(P\) now be a sharp polytope of the current dimension outside \(\mathcal H\). It is neither a nontrivial product nor a join, by induction on the factors, and it is not centrally symmetric by Section 5. All proper faces are in \(\mathcal H\).

Suppose first that \(F\) is a product as in (5). No \(K_i\) is a product. We spell out the key obstruction. If the width drops strictly in a factor \(j\), consider a different factor \(i\) and any face \(Q\) of \(K_i\) meeting both layers, possibly \(K_i\) itself. Write \(C\) for its bottom. A facet \(L\) of \(Q\) meeting both layers cannot intersect \(C\) in a nonempty face \(B\) of codimension at least two in \(C\).

Indeed, pull back \(Q\) in (5), then pull back \(L\). Both are faces in succession since projection is onto and the corresponding exposing functionals pull back. Every horizontal slice is the product of the new slice with the unchanged ones. At interior heights, a slice of a convex polytope meeting both layers has dimension one less than its dimension, since that height meets its relative interior. Dimensions of products add, so the second pullback is a facet of the first. If \(B\) has codimension at least two, take the difference of two normalized slacks of distinct facets of \(C\) containing \(B\). It vanishes on \(B\) and takes both signs on \(C\). Extend this objective to the block and add, in block \(j\), a sufficiently large multiple of the strict-width-loss objective. By additivity of ranges in a product, the bottom range is now strictly longer than the top range. A height tilt puts the latter strictly inside the former. On the lifted facet both bottom extrema are missed, a violation of coverage. This argument uses coverage on a possibly proper face.

If \(K_i\) is centrally symmetric, it is a Hanner polytope by induction, and a free sum since it is not a product. Its dimension is at least three. In this free sum its bottom facet is \(G*H\), where we may arrange \(\dim G>0\). The mixed facet \((-G)*H\) meets the bottom in \(H\), of codimension \(\dim G+1\). Here the summands are centered and \(-G\) lies on the opposite layer. This contradicts the obstruction.

Otherwise \(K_i=Y*Z\) by the construction of \(\mathcal H\), and \(F_i=G*Z\) for a facet \(G\) of \(Y\) (possibly empty for a point). If \(A_i\) has positive dimension, descend through join decompositions in \(Y\), keeping the whole upper layer and its corresponding bottom facet. In a centrally symmetric terminal factor the two layers are opposite facets. In a product with bottom \(U' \times V\) in \(U\times V\), take a crossing edge of \(U\) times an edge of \(V\). The crossing edge exists by connectivity. The descent cannot terminate at a point or a segment because the top has positive dimension. This gives a face \(R\) of dimension at least two with both layers facets. For a vertex \(z\) of \(Z\), take \(Q=R*\{z\}\) and \(L=R_{\rm top}*\{z\}\). The bottom intersection is just \(z\), of codimension \(\dim R\). Again impossible.

Thus a strict drop in one factor forces all others to have point tops. Each of these gives a strict drop in turn. All tops are points and \(P\) is a pyramid. If no width drops, every \(A_i\) is full-dimensional and a facet of \(K_i\) disjoint from \(F_i\). A nontrivial join is impossible by Section 4, so every \(K_i\) is centrally symmetric and (5) gives central symmetry of \(P\). Both outcomes are contradictions.

Here is a separate linear argument for a centrally symmetric facet \(F\). Center it at zero and take one normalized slack \(h\) from each opposite pair \(h,1-h\). If \(h\) varies on \(A\), its binary extension has both levels there. Each level set is a facet of \(P\), since it contains a facet of \(F\) and a top point. For a generic horizontal objective with maxima \(v\) on \(F\), \(a\) on \(A\), tilt upward to force maximum \(a\) and minimum \(-v\). Coverage of both level facets gives \(\widetilde h(a)=h(v)\) for each varying \(h\).

Let \(U\) be the span of normals of varying pairs and \(Z\) that of the others. Any \(u\in U\) has \(u(a)-u(v)\) constant over these generic pairs, by linear combination. If also \(u\in Z\) then \(u(a)\) is constant on \(A\), hence \(u(v)\) constant on all vertices of \(F\). Every such vertex occurs by taking a generic objective in its open normal cone. Thus \(u=0\), and the dual is \(U\oplus Z\). The facet inequalities of \(F\) split along these coordinates. Product indecomposability forces one space to vanish. If \(U=0\), then \(A\) is a point. If \(Z=0\), the difference \(a-v\) is fixed and every vertex of each layer occurs, so the layers are translates. This proves the pyramid or prism conclusion without a triangle-connectivity argument.

## 7. The join layer

The remaining facets are joins. Fix \(F=F_1*\cdots*F_k\), with \(k\ge2\), into join-indecomposable factors. Use evaluation coordinates in \(\bigoplus_i A(F_i)^*\) and the affine hyperplane of total mass one. A vertex \(p\) from part \(i\) gives \(\delta_p\) in that block. This realizes the join since affine functions on different parts can be prescribed independently.

For distinct top vertices \(x,y\), put \(d=x-y\) and
\[
 \alpha_i=\max_{h\in E(F_i)}d_i(h),\qquad
 \beta_i=-\min_{h\in E(F_i)}d_i(h).
\]
They are nonnegative integers by (4) applied to extreme effects supported on one part. The sums are equal by complementation and total mass zero, at most one by the width bound applied to the tuple of maximizers, and positive since effects span. Thus each sum equals one. If the two contributions are in the same block, only that block varies and its mass change is zero. Otherwise
\[
                         x-y=\delta_p-\delta_q                           \tag{6}
\]
in two distinct blocks. Indeed, the positive block is nonnegative on positive affine functions by scaling, and has mass one by complementation. It is evaluation at a point of the block by separation. All facet slacks evaluate to zero or one by (4), so that point is a vertex, since the slacks separate vertices. Apply this also to the negative block with the sign reversed.

The mass vectors of vertices therefore differ by roots \(e_i-e_j\) or zero. Subtract one reference mass vector. Two distinct nonzero resulting roots must have common positive or common negative index, since their difference must be a root. Any third must share the same common index. Up to translation and overall sign, distinct mass classes are indexed by a subset of the basis vectors. If all masses agree, all variation is in a single block by comparing with one reference vertex. Otherwise blocks outside the indexing subset are constant, by (6) across classes and subtraction within a class. If any block is constant, translate the upper layer to make all constant blocks zero and place total mass one in the remaining blocks. Then those remaining blocks together with height carry a join factor, and the excluded bottom blocks split off. A point top is a pyramid. Thus all \(k\) mass classes occur.

For \(k\ge3\) choose the common orientation so mass differences from class \(i\) to \(j\) are \(e_i-e_j\), reversing top differences if necessary. In any block \(i\), all points outside class \(i\) have the same component. Indeed compare points in different outside classes by (6), and two in the same outside class via a second outside class. Subtracting these constants in all blocks leaves a single vertex evaluation at each top vertex. For \(k=2\), let the classes be \(X,Y\) with cross mass change \(e_1-e_2\). Within either class all variation is confined to a single block by subtraction. If distinct blocks can be assigned to the two classes, (6) gives the same conclusion or its simultaneous negative, with singleton classes assigned either way.

**Uniform two-block obstruction.** The remaining possibility is that both classes vary only in block 1, after relabeling. In (6) write \(x-y=\delta_{r(x,y)}-\delta_q\) for \(x\in X,y\in Y\), with \(q\) fixed. Choose two binary effects \(a,b\) of \(F_1\) detecting the variation in \(Y,X\), respectively. Then \(a(r(x,y))=A_y,\ b(r(x,y))=B_x\), with both binary functions nonconstant. For example, the former expression is a sum of a term in \(x\) and one in \(y\), and variation in \(y\) already uses width one. Choose \(x_i,y_i\) with \(B_{x_i}=A_{y_i}=i\), and put \(r_{ij}=r(x_i,y_j)\). The following functions are affine since their top differences across classes agree with their bottom linear parts by (6), determining the top values up to a height multiple.

| | \(F_1\) | \(F_2\) | \(x\in X\) | \(y\in Y\) |
|---|---|---|---|---|
| \(h\) | \(a\) | 0 | 1 | \(1-A_y\) |
| \(g\) | \(b\) | 1 | \(B_x-1\) | 0 |

On the exposed face \(Z=\{h=0\}\), \(g\) is an effect. But in the full affine space
\[
                 r_{11}-x_0=r_{10}-r_{00}+q-y_1 .
\]
All four points on the right are in \(Z\), so any extension has difference \(1-0+1-0=2\) on the left. This is impossible. The argument includes \(F_2\) a point.

We have proved that the top is, up to translation, either \(C\) or \(-C\), where \(C=C_1*\cdots*C_k\) with \(C_i=\operatorname{conv} S_i\) for nonempty vertex subsets \(S_i\) of \(F_i\). Reflection uses any chosen origin in the bottom affine space. Both orientations have width \(w_C\).

## 8. The orientations

**Reflected top.** The following argument uses just one facet slack. Suppose the selected vertices of a part \(B=F_i\) are a nonempty proper subset. Some facet \(G\) of \(B\) misses both a selected vertex \(z\) and an omitted vertex \(x\). Otherwise every facet slack has support only on selected vertices or only on omitted ones. Since the slacks span all affine functions on \(B\), setting all entries on one side of this partition to zero preserves the affine value space. Independent prescription on the two sides gives a nontrivial join of \(B\).

Let \(a\) be the normalized slack of \(G\). Take the affine function equal to \(a\) on \(B\) and one on all other parts. Give it complementary values on the reflected top. Its zero set \(Z\) is an exposed face containing the bottom \(G\), the top vertex corresponding to \(z\) and the top vertex corresponding to any selected \(y\) from another part. Its bottom vertices are exactly the vertices of \(G\).

On \(B\) take an affine function \(u\) with \(u(x)>1\) and all other vertex values in \([0,1]\), obtained by rescaling a strict exposing objective. Put zero on the other parts and the complementary values on the top. The resulting affine function is an effect on \(Z\) since \(x\) has no top copy. Any extending effect \(v\) must equal \(u+ca\) on \(B\), since it agrees on \(G\). The two specified top values imply \(v(z)-v(y)=u(z)-u(y)\), hence \(c=v(y)\ge0\). Thus \(v(x)>1\), a contradiction. This proves \(C=F\), giving central symmetry. The proof allows the entire complementary part to be a point. See [the Lean argument](../Lean/WinterNegative.lean).

**Unreflected top.** Write normalized facet slacks as \(h+ct\). A negative \(c\) forces \(h=1\) on all selected vertices and \(c=-1\) by binary values on the two layers. At least one such slack exists by boundedness. At height one, inequalities with \(c\ge0\) are automatic on \(F\). Thus \(C\) is the intersection in \(F\) of the sets \(h=1\) for all negative coefficients, hence a face. If \(C=F\) this is a prism.

Fix one slack \(h-t\). For any omitted vertex \(x\in F_i\), choose another such slack \(k-t\) with \(k(x)=0\), possible by the intersection formula. Suppose \(h(x)=1\). On the bottom take the objective \(h-k\) in part \(i\) and \(-2h\) in every other part, with height coefficient \(1/2\). Its value is \(1\) at \(x\) and \(-2\) at a selected bottom vertex of a different part. On the bottom zero set of \(h-t\) the values are between \(-1\) and 0. On the upper layer they are \(1/2\) or \(-3/2\). These strictly intermediate values contradict coverage. Therefore \(h\) is precisely the indicator of the selected vertices.

Choose a part \(i\) with \(S_i\) proper. Let \(h_i\) equal \(h\) on that part and zero elsewhere, with height coefficient zero. On the face \(Z=\{h_i=0\}\) consider \(b+t\), where \(b\) is any effect on \(F_i\) and zero on the other parts. This is an effect on \(Z\). In fact the only top vertices in \(Z\) come from other parts. Any extension must have height coefficient one because \(Z\) contains the vertical pair above a selected vertex in another part. Therefore the extension must vanish on the selected bottom vertices of \(F_i\), while agreeing with \(b\) at every omitted vertex of \(F_i\). As \(b\) ranges over the effects, this implies that the homogeneous linear spans of the selected and omitted evaluations are independent. A vector in their intersection is annihilated by every \(b\), hence zero. This is a nontrivial join decomposition of \(F_i\), the last contradiction.

This completes the simultaneous induction and the proposed proof. \(\square\)

## 9. Scope and further questions

The argument uses ordinary finite-dimensional polytope theory, separation and change of variables. In particular the symmetric induction uses neither a lower volume-product bound nor a Banach-space classification. The new ingredients to audit include the exact restriction-image formula (1), the polar square argument, the uniform two-block obstruction and the vertical-pair argument in Section 8. Their mathematical priority remains to be checked independently. The companion files give local audits and more detailed formal statements. The Lean proof of the main theorem uses the [matched product criterion](MatchedProducts.md) and [mixed-face rigidity](MixedRigidity.md) in place of parts of Sections 4–6. The [incidence criterion](Incidence.md) is an additional consequence.

