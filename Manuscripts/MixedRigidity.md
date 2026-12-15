# Binary rigidity of a two-layer polytope

## Statement

Let $K$ be a full-dimensional polytope in $\mathbb R\times E$, with vertices in heights 0 and 1 and both heights attained. Write $F$ and $A$ for its bottom and top, viewed in $E$. Assume $\dim F=\dim E$ and that $K$ is two-level, meaning each facet admits a nonnegative affine defining function with values in $\{0,1\}$ at every vertex. No extension property is required in the theorem below. The word *mixed* means meeting both layers.

**Theorem.** The following conditions are equivalent.

1. For every mixed face $Q$ of $K$ (including $K$) and every mixed facet $L$ of $Q$,
   $\dim Q_0\le\dim L_0+1$.
2. Every mixed face $Q$ has $\dim Q=\dim Q_0+1$.
3. Every linear objective on $E$ with a unique maximizer on $F$ also has a unique maximizer on $A$.
4. Up to a height-preserving affine change of variables, there are polytopes $B,C$ with
   \[
      F=B\times C,\qquad A=B\times\{0\},\qquad
      K=B\times\operatorname{conv}\big((\{0\}\times C)\cup\{(1,0)\}\big).
   \]
   Here the height in the last display is taken from the second factor. Either $B$ or $C$ may be a point.

Thus a single incidence inequality identifies the whole two-layer structure. Condition 3 says that the normal fan of $F$ refines that of $A$, even when the latter has lineality.

## Proof

For $1\Rightarrow2$, set $d(Q)=\dim Q-\dim Q_0-1$. This integer is nonnegative since $Q$ contains a point off the bottom. If $L$ is a mixed facet of $Q$ then $d(L)\le d(Q)$ by 1. Each mixed face is joined to $K$ by a saturated chain, and every member of that chain contains the chosen face, hence is mixed. Now $d(K)=0$.

For $2\Rightarrow3$, let $u$ have maximum values $m_0,m_1$ on $F,A$ respectively. The objective $u(x)+(m_0-m_1)t$ exposes a mixed face consisting of the convex hull of the two maximizing faces. When the bottom maximizer is a point, the mixed face has dimension one. Its top is a point too.

For $3\Rightarrow4$, choose an objective $u_x$ uniquely exposing each vertex $x$ of $F$, and denote its unique top maximizer by $a(x)$. Call an affine function $f(t,z)=c+\lambda t+l(z)$ a bit if all its vertex values belong to $\{0,1\}$. Then
\[
                 f(0,x)=f(1,a(x))
       \qquad\text{for every bit varying on the top.}              \tag{1}
\]
Indeed, suppose the two values disagree. On replacing $f$ by $1-f$ if needed, they are 1 and 0 respectively. Pick a top vertex $b$ maximizing $u_x$ among those at bit 1. Put $r=u_x(a(x))-u_x(b)>0$. The horizontal objective $u_x+r l$ is still uniquely maximized by $x$ on the bottom. On top, its maximum on the zero class is attained at $a(x)$ and its maximum on the one class at $b$, now with equal values. This contradicts 3. This argument needs only a finite maximum, with no generic perturbation.

Use any complete defining family of bits for $K$, for instance its normalized facet slacks. Let $U$ be the span in $E^*$ of the horizontal parts of the bits varying on top, and $Z$ the span of the others. The two spaces together span $E^*$ since the bottom is bounded. For $l\in U$, (1) gives
\[
 l(x-y)=l(a(x)-a(y))
\]
for all bottom vertices $x,y$. The right side vanishes for $l\in Z$. The bottom spans $E$ affinely, so $U\cap Z=0$.

In the coordinates $E=U^*\oplus Z^*$ the bottom inequalities separate. Thus $F=B\times C$, where $B$ and $C$ are the corresponding projections. Choose one bottom vertex $x$ and shear by subtracting $t(a(x)-x)$. By (1), every varying bit now has zero height coefficient. All its inequalities are therefore unchanged in every layer. The other inequalities involve only height and the $Z^*$ coordinate. This coordinate is fixed on the top because all the corresponding bits are constant there and their horizontal parts span $Z$. The top is exactly $B$ times this point, by the complete inequality description. A second shear in the $Z^*$ coordinate makes $A=B\times\{0\}$. Taking the two-layer convex hull proves 4.

Finally, every mixed face of a pyramid with horizontal base is the join of its apex and a nonempty base face. Faces of a product are products of faces. Thus 4 implies 2, and 2 implies 1 by subtracting the two dimensions. This proves the equivalence.

## Application to the Winter classification

Consider a synchronized product $P=K\times_t T$ with a supporting product bottom and full-dimensional bottom factors. Suppose every effect on any exposed face of $P$ extends to an effect on $P$. In each block the top and bottom are the only vertex heights and the block is two-level. Here are two direct arguments for the needed hypotheses.

* Effect extension passes to any affine retract. Given $r:P\to K$ with affine section $s:K\to P$, the inverse image of an exposed face of $K$ is exposed in $P$. Pull back the effect by $r$, extend it, and compose with $s$. For the projection of a synchronized product, choose arbitrary points $y_i$ of the other factor at heights $i=0,1$, and set $s(t,x)=(t,x,(1-t)y_0+ty_1)$. Thus the blocks inherit effect extension, which gives two-levelness. There is no need to realize a block as a face.
* If some objective is strictly narrower on $T_1$ than on $T_0$, the tilted objective in [AuditMixed.md](AuditMixed.md) gives condition 1 on $K$. Only the full extension property, including restrictions to faces, is used.

Consequently either $K$ is a pyramid over the bottom, or it splits off a positive-dimensional factor $B$ independent of height. In the latter case $P$ itself is a product. If $P$ is product-indecomposable and both bottom factors have positive dimension, the first conclusion forces a strict width drop in $K$ in turn. Exchanging the blocks gives a point top in $T$ too. The original $P$ is then a pyramid. The entire strict-width-loss branch thus avoids induction on Hanner types, crossing edges, central symmetry of blocks and descent through joins.

The two-level hypothesis matters. For example, replace $A$ by a positive contraction of a full-dimensional $F$ about an interior point. Condition 3 still holds but 4 fails by volume comparison, since the top is full-dimensional and smaller than the bottom.

## A wider formulation and related work

The implication from 3 to 4 holds for every $K$ admitting an affine embedding with all vertices binary. Choose as bits the coordinate functions of such an embedding. The argument through $U\cap Z=0$ still applies, because the horizontal parts of the embedding coordinates span $E^*$. The rest has a short replacement when the bits do not define the body by inequalities.

After the two shears, write $\pi_B,\pi_C$ for the projections to $U^*,Z^*$. Let $B=\pi_B F$ and $C=\pi_C F$. The matching argument places every $\pi_B x$ above the corresponding bottom vertex, and the entire top lies in the horizontal subspace $Z^*=0$. For a generic horizontal objective $(p,q)$, its unique bottom maximizer $(b,c)$ has matching top maximizer $(b,0)$. Indeed, the first-tie argument works with any such exposing objective. Hence $p$ has maximum $p(b)$ on both $B$ and $\pi_B A$. Taking $q=0$ by continuity shows $\pi_B A=B$. Also, for all $p,q$ and $r>0$, the support function of $F$ satisfies
\[
 h_F(p,q)=h_F(rp,q)+(1-r)h_B(p).
\]
To see this first choose $(p,q)$ with unique maximizers for both objectives $(p,q)$ and $(rp,q)$. At either maximizing vertex the value of $p$ is $h_B(p)$, by matching. Comparing these two vertices proves equality. Such pairs are dense, so continuity gives the identity without restrictions. Letting $r$ decrease to zero gives $h_F=h_{B\times C}$, as needed.

This wider formulation is closely related to [Higashitani, Padrol and Sanyal, *Indecomposability of 0/1-polytopes*, Theorems 1.1 and 3.2](https://arxiv.org/pdf/2605.22594). Their deformation results give a second route. Normal fan refinement makes $A$ a summand of a positive multiple of $F$. In a binary realization of $F$, the deformation cone permits only independent scalings of the Cartesian factors. The coordinates of the two layers come from the same binary embedding, so each scaling is zero or one by coordinate widths. The exact first-tie proof supplies a direct argument using only binary values and affine objectives. The structural statement should therefore be viewed in light of this prior work. For a different approach to recognizing products from slack matrices see [Aprile et al., *Slack matrices, k-products, and 2-level polytopes*](https://arxiv.org/abs/2106.12829).

## Formal interfaces

[WinterMixed.lean](../Lean/WinterMixed.lean) derives condition 1 from the width loss and effect extension in the synchronized body. [WinterRectangle.lean](../Lean/WinterRectangle.lean) derives the synchronization and binary tests in the actual ambient space. [WinterRetract.lean](../Lean/WinterRetract.lean) verifies the affine retraction principle and strict descent in dimension of both projected hulls.

[WinterRigidity.lean](../Lean/WinterRigidity.lean) verifies the dimension descent, the unique top maximizer and the first-tie proof. [WinterMatchedProduct.lean](../Lean/WinterMatchedProduct.lean) uses the matching property in the sharp case to exhibit the geometric summands. [WinterWidthDrop.lean](../Lean/WinterWidthDrop.lean) discharges the strict-width-loss branch of the minimal-counterexample argument. The separate equivalence for arbitrary binary embeddings is proved on paper here.
