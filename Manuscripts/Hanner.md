# Equality in the centrally symmetric flag bound

**Companion proof to “Facet recursion for Makai volume and equality in Winter's flag bound”.** This manuscript addresses [Winter, Conjecture 3(i)](https://arxiv.org/pdf/2610.09990) in every dimension. It uses the geometric recursion and equality criterion proved in the companion, together with the classical structure theorem of Hansen and Lima. It does not assume the symmetric Mahler conjecture. This is a research draft for independent review.

## 1. Statement

For a centrally symmetric polytope $P=-P\subset\mathbb R^d$ with nonempty interior, let $Q=P^\circ$ and let $\mathcal F(P)$ be the number of maximal chains of nonempty faces.

**Theorem.** The equality
\[
           |P|\,|Q|=\frac{2^d}{(d!)^2}\mathcal F(P)
\]
holds if and only if $P$ is a linear image of a Hanner polytope.

Call equality *sharpness*. It passes from $P$ to $Q$ because polarity reverses the proper-face lattice and the volume product is unchanged. It suffices below to consider $d\ge1$.

## 2. From sharpness to extension and sections

We spell out the input from the companion. For a general polytope $K$ write $W(K)=(\dim K)!^2 |K||(K-K)^\circ|$, computed in its own affine space. If $W(K)=\mathcal F(K)$, the facet recursion implies that on each positive-dimensional face $E$ of $K$, every generic functional has at least one of its extreme vertices in each facet $F$ of $E$. Otherwise one summand in the recursive estimate is strict. This statement includes $E=K$ and is hereditary.

**Lemma 1.** On a sharp polytope $K$, symmetric or otherwise, any real affine function on a nonempty face $F$ extends affinely to $K$ with exactly the same range.

**Proof.** First take a facet inclusion $F\subset E$. Start with any affine extension $h$ to $E$ and an affine function $p$ vanishing on $F$ and strictly positive at every other vertex of $E$. For a parameter $s\in\mathbb R$ consider $h+sp$. To keep the minimum of $h|_F$ unchanged one must have $s\ge l$ for some finite $l$, by the finitely many vertex inequalities. To keep its maximum unchanged one must have $s\le u$ for some finite $u$. If $u<l$, a parameter between them makes both extremes lie strictly outside the range on $F$. This persists after a small generic perturbation, contradicting the extremal-pair condition. Thus $l\le u$ and one can extend. Apply this argument along any saturated chain from $F$ to $K$. $\square$

**Lemma 2.** If $K=-K$ is sharp and $F$ is a nonempty proper face, then
\[
             K\cap\operatorname{span}F=\operatorname{conv}(F\cup -F).      \tag{1}
\]
Here $\operatorname{span}$ means linear span, not the parallel subspace.

**Proof.** Let $h$ be a linear functional on $\operatorname{span}F$ with $|h|\le1$ on $F$. Write the range on $F$ as $[c-r,c+r]$ with $r\ge0$ and $|c|+r\le1$. For $r>0$ extend $(h-c)/r$ from $F$ to an affine function on $K$ of range $[-1,1]$ by Lemma 1. Since $K$ is symmetric, this affine extension has zero constant term. Denote the linear extension by $g$ and for $r=0$ put $g=0$. Choose any supporting functional $p$ with $p=1$ on $F$ and $|p|\le1$ on $K$. Then $cp+rg$ agrees with $h$ on $F$, hence on its linear span, and is bounded by 1 in absolute value on $K$. Separating any point of the section outside $\operatorname{conv}(\pm F)$ would contradict this extension statement. This proves (1). $\square$

## 3. A dual face argument

For a nonempty proper face $A$ of $P$ let $A^*=\{y\in Q:\langle y,x\rangle=1\text{ for all }x\in A\}$. Write $L_A=\operatorname{span}(A-A)$. By face duality, $\dim A^*=d-1-\dim A$ and $0\notin\operatorname{aff} A^*$, hence
\[
      L_A^\perp=\operatorname{span} A^*.
\]
Applying Lemma 2 to the sharp polar $Q$ gives
\[
        Q\cap L_A^\perp=\operatorname{conv}(A^*\cup -A^*).                 \tag{2}
\]

**Lemma 3.** Let $P$ be any centrally symmetric polytope whose polar satisfies (2) for every nonempty proper face $A$. Any two disjoint nonempty faces $A,B$ of $P$ lie in opposite parallel supporting hyperplanes.

**Proof.** Fix $B$ and, if possible, take a counterexample $A$ minimal by inclusion. The desired opposite supports are equivalent to $B^*\cap(-A^*)\ne\varnothing$.

If $A=\{x\}$, choose $y\in B^*$ exposing exactly $B$. Then $\langle y,x\rangle<1$. Every functional is constant on this singleton, so $y\in L_A^\perp$.

If $\dim A>0$, for each facet $C$ of $A$ minimality gives
\[
        y_C\in B^*\cap(-C^*).
\]
The restriction of $y_C$ to $A$ has minimum $-1$ attained on $C$ and is nonconstant since $A$ is a counterexample. Its gradient along $L_A$ is a strictly positive multiple of the unit inward normal of $C$ within $A$. These gradients admit a positive convex combination equal to zero. Indeed the sum of facet areas times their unit inward normals vanishes by the divergence theorem on $A$ applied to constant vector fields, and one divides those weights by the positive gradient lengths and normalizes. The same assertion holds for an interval using zero-dimensional area one. Thus a positive convex combination $y$ of the $y_C$ belongs to $B^*$ and annihilates $L_A$. It is constant on $A$ with value strictly below 1, since each $y_C$ attains $-1$ somewhere on $A$ and all are bounded above by 1.

In either case, (2) expresses $y$ as a convex combination of a point of $A^*$ and a point of $-A^*$ with strictly positive weight on the latter. As $B^*$ is a face and contains $y$, that latter point belongs to $B^*$. This is the forbidden opposite support, a contradiction. $\square$

A useful reformulation is that it suffices to know the section identity on the polar, with no volume or flag hypotheses in Lemma 3.

## 4. Conclusion and references

For completeness, the opposite-support property gives the three-ball intersection property directly. In the norm with unit ball $P$, take arbitrary $x,y$. Among all $z$ satisfying
\[
 \|z\|+\|x-z\|=\|x\|,\qquad \|z\|+\|y-z\|=\|y\|
\]
choose one maximizing $\|z\|$. The feasible set is compact and contains 0. Write $u=x-z$, $v=y-z$. If both are nonzero, the minimal faces of $u/\|u\|$ and $v/\|v\|$ are disjoint. Otherwise a point $w$ in their intersection permits subtracting a small $\epsilon w$ from both residuals and dropping both norms by $\epsilon$, since each normalized residual lies in the relative interior of its minimal face. The triangle inequality forces $\|z+\epsilon w\|=\|z\|+\epsilon$, contradicting maximality. By Lemma 3 the disjoint faces have opposite supports, so $\|x-y\|=\|u\|+\|v\|$. This identity is automatic when one residual vanishes.

We have obtained a point $z$ whose distances to the three centers $0,x,y$ sum in pairs to the corresponding center distances. Translate to any three centers. If the three closed balls are pairwise intersecting, either $z$ is in all of them or precisely one radius falls short of the corresponding distance. In that case move $z$ toward that center by the shortfall. The other two radii each have at least that much spare length by the pairwise inequalities, giving a common point.

[Hansen and Lima, Corollary 7.4, p. 15](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6287-11511_2006_Article_BF02392457.pdf) now identifies the norm as an iterated $\ell_1$ and $\ell_\infty$ sum of real lines. Its unit ball is a Hanner polytope up to linear equivalence. The older characterization by disjoint faces is also recalled in [Lima, p. 37](https://www.numdam.org/article/AIF_1978__28_3_35_0.pdf). Conversely every Hanner polytope is sharp by the product and free-sum argument in Section 3 of the companion. This proves the theorem.

The argument uses the polar symmetry of the equality and does not classify nonsymmetric sharp polytopes. In particular it does not prove Winter's Conjecture 3(ii).

## 5. A second proof of the dual implication and its Lean scope

The file **HannerDual.lean** proves the finite geometric implication from the polar extremal-pair condition along face chains to opposite supporting hyperplanes. Its proof avoids the facet-area balancing identity of Section 3.

Index the vertices of $Q$ by a finite set $I$ and write $L_i$ for their evaluations on the primal space. Thus $P=\{z:L_i(z)\le1\ (i\in I)\}$. For a boundary point $a$, let $J(a)=\{i:L_i(a)=1\}$ and $A(a)=\{v\in P:L_i(v)=1\ (i\in J(a))\}$. This is the smallest face containing $a$. Every nonempty proper face is obtained by choosing a relative interior point. The finite sets of labels are symmetric under $L_i\mapsto-L_i$ and every nonzero direction has a strictly positive evaluation by boundedness.

Suppose $A(a)$ and $A(x)$ are disjoint and $L_j(a)>-1$ for all $j\in J(x)$. Choose such a counterexample with as few inactive labels at $a$ as possible. By symmetry $L_i(x)>-1$ on $J(a)$. On the polar face indexed by $J(a)$ extend the objective $y\mapsto y(x)$ by Lemma 1. There are $u$ and $c$ with
\[
 L_i(u)+c=L_i(x)\quad(i\in J(a)),\qquad
              -1<L_j(u)+c\le1 \quad(j\in I).
\]
Put $d=x-u-ca$. Then $L_i(d)=0$ on $J(a)$. For $j\in J(x)$, $L_j(d)=1-L_j(u)-cL_j(a)\ge0$. Indeed for $c>0$ use the upper bound at $j$ and $L_j(a)\le1$, with strict inequality if $L_j(a)<1$. For $c\le0$ use the strict lower bound at the opposite label and $L_j(a)\ge-1$, giving strict inequality in that case. Since $a$ lies outside $A(x)$, at least one of these evaluations is strictly positive. In particular $d\ne0$.

Now increase $t$ from zero in $a+td$ until the first previously inactive inequality becomes tight. The stopping time is the minimum of $(1-L_i(a))/L_i(d)$ over the nonempty set of positive denominators. It is finite and positive. The new minimal face is contained in $A(a)$, while all labels in $J(x)$ still evaluate strictly above $-1$. This contradicts minimality. The resulting opposite label supports the entire two faces by symmetry and their defining tight equalities.

The Lean theorem **HannerDual.Model.hanner_condition** includes the finite extension step, its iteration, the tangent direction and the strict decrease of the inactive label count. It is a theorem for arbitrary finite symmetric systems of real linear forms satisfying the explicit boundedness and polar covering hypotheses. The identification of the polar chains with these hypotheses from equality of the two volumes, and the classical Hanner–Hansen–Lima classification used after this step, remain outside the Lean proof.
