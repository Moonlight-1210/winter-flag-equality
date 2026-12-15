# A two-dimensional range of numerical indices with common affine extension thresholds

*Research draft, 15 December 2026. Companion to [NumericalSquare](NumericalSquare.md). All decimal constants denote exact rationals.*

## 1. Joint realization

For the full space $A(K)$ of real continuous affine functions on a compact convex set $K$, consider the pair of numerical indices $(n,n_1)$, with $n_1$ restricted to rank-one operators. The following region has nonempty interior in $\mathbb R^2$.

**Theorem.** For every
\[
 \boxed{\qquad
        \frac{100000}{205701}\le r\le\frac{100000}{205641},
           \qquad r\le s\le\frac{4863}{10000}
        \qquad}                                                     \tag{1}
\]
there exists a compact metrizable convex set $K$ satisfying
\[
                     n(A(K))=r,\qquad n_1(A(K))=s .
\]
Both infima are attained. A norm-one operator of rank two with cube zero attains $r$. In particular for $r<s$ the lowest rank of a minimizing operator is exactly two. The diagonal also admits a square-zero rank-one minimizer by [NumericalSquare](NumericalSquare.md) with the same choice of ordinary index.

All these sets satisfy properties 1–4 of [NumericalSquare, Section 1](NumericalSquare.md). In particular they have a common extreme boundary, order-isomorphic finite-dimensional face posets, and all their nonempty finite-dimensional faces are exposed simplices and continuous affine retracts. The specified nested exposed Bauer simplices $F_p$, $0\le p<1$, have the same extension and retraction tests in every example. The common extension criterion for a bound $M$, both separately on the unit ball and by a bounded linear operator, is
\[
              M\ge1,\qquad 50000/50001+p<(1-p)M .
\]
The common retraction criterion is $p<1/400008$.

Thus even after fixing this family of tests **and** $n$, the index $n_1$ can fill a nondegenerate interval. The claim concerns these tests on the indicated faces. It does not assert that the entire closed-face lattices agree. Separation of numerical indices on general spaces and continuity of $n_1$ under equivalent renormings are classical, see [Chica, Martín and Merí, Proposition 3.8 and Example 4.1](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf).

## 2. The path of spaces

Use the forty-interval function system $X_q$ of [NumericalSquare, Section 2](NumericalSquare.md). Recall that its two encoded means have the form $y_U=(x_U,z_U,w_U)$ in $\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^5$ for $U=L,H$. We write $x=x_L$, $z=z_L$. The isolated coordinates are
\[
      Q_i f=\ell_i(x,z)+(1+\delta)w_{L,i}-\delta w_{H,i},
            \qquad \delta=10^{-5}.
\]
Let
\[
  2.0564\le A\le2.057,\qquad 0\le t\le1,\quad
  B=1.47+0.26t,\qquad C=0.778-0.058t.
\]
Use the five forms
\[
       \ell_0=Az,\quad \ell_1=Cx+Bz,\quad
       \ell_2=-Cx+Bz,\quad \ell_3=\ell_4=0 .
\]
Write $X_{A,t}$ for this space and $k=(A+\delta)^{-1}$. All forms meet the conditions of the common class, so the compact convex state spaces have precisely the required face properties. At $t=0$ the argument of [NumericalSquare, Section 3](NumericalSquare.md) gives $n=n_1=k$.

## 3. The ordinary index is constant along each path

The bound $\|q_i\|\le A+\delta$ on the two means and the base estimate $\|RT\|\le v(T)$ give $n(X_{A,t})\ge k$. Here $R$ denotes restriction to the forty intervals. As in [NumericalSeparation, Section 2](NumericalSeparation.md) put $h=(0,-1,1,-1,1)$ and let $e_0$ be the zeroth coordinate vector. Define $T$ by returning the constant-interval function with the following means.
\[
               (0,kx,kzh),\qquad (0,0,kzh-kxe_0).
\]
On the unit ball the base norm of the output is at most $k$ and the isolated values are
\[
                      x,\quad k(Bx-z),\quad k(Bx+z),\quad -kz,\quad kz.
\]
They have modulus at most one by the row norm estimate. Input with identical means $(1,0,0)$ and constant intervals is in the unit ball and makes the zeroth output one. The operator has norm one, its third power is zero, and its range has dimension two by testing also the scalar direction $(0,1,0)$.

We check the active output rows on the unit ball. Put $u=|x|$, $v=|z|$, $\epsilon=2\delta$. Each input satisfies
\[
       u+v\le1,\qquad u+v+|\ell_i|\le2+\epsilon .
\]
On an active row $|Q_i f|=1$ we also have $u+v-\epsilon\le|\ell_i|$. These are immediate from the bound $1-u-v+\epsilon$ on the cube contribution.

If row zero is active then $u-1.057v\le\epsilon$. The pair of rows 1 and 2 gives $(1+C)u+(1+B)v\le2+\epsilon$. Hence
\[
      u\le \frac{1.057(2+\epsilon)+(1+B)\epsilon}
                     {1.057(1+C)+1+B}
          \le \frac{100000}{205701}\le k .
\]
For the middle inequality cross multiply. The resulting difference is affine in $t$ and nonnegative at both endpoints.

For activity of row 1 it suffices to treat $Cx+Bz\ge u+v-\epsilon$, by simultaneous negation. The target is $|Bx-z|\le1$. Denote $m=3.0564$. We have
\[
 (1-C)x-(B-1)z\le\epsilon,\qquad x+z\le1.
\]
Multiply respectively by $B+1$ and $B(B-1)-(1-C)$, both nonnegative. The sum bounds $(B-C)(Bx-z)$ above by
\[
               (B+1)\epsilon+B(B-1)-(1-C)\le B-C .
\]
For the other sign write $X=-x$. We have
\[
        (1+C)X-(B-1)z\le\epsilon,\qquad X+m z\le2+\epsilon,
\]
the latter by row zero. Multiply by $mB-1$ and $B(B-1)+1+C$ respectively. The sum bounds $(m(1+C)+B-1)(BX+z)$ above by
\[
      (mB-1)\epsilon+\big(B(B-1)+1+C\big)(2+\epsilon)
                    \le m(1+C)+B-1 .
\]
Each of these last two scalar comparisons follows because the right side minus the left is a concave quadratic in $t$, positive at $t=0,1$. This proves the target. For row 2 replace $x$ by $-x$. The last two rows require only $v\le1$. The active-coordinate formula now gives $v(T)\le k$, and therefore $n(X_{A,t})=k$.

## 4. A uniform rank-one obstruction at the other endpoint

At $t=1$ we have $B=1.73$, $C=0.72$. Put $\rho=0.4863$. Suppose $\|S\|=1$, $v(S)\le\rho$, and the functionals $Q_i S$ for $i=0,1,2$ span at most one dimension. Choose $\|f\|<1$ with $\|Sf\|>0.9999$. The base norm of $Sf$ is at most $\rho$. Every isolated row except zero has modulus at most $(1.73+\delta)\rho<0.9999$. Thus $\varphi=Q_0 S$ satisfies $|\varphi(f)|>0.9999$. Writing $(a,b,w)$ for the first mean of $Sf$ gives
\[
 |b|\ge\frac{0.9999-\rho-\epsilon}{1.057},\qquad
 |Q_j Sf|\ge 2.73|b|-\rho-\epsilon>0.84\quad(j=1,2).
\]
Indeed the cube perturbations have modulus at most $\epsilon$, while $|a|+\|w\|_\infty\le\rho-|b|$. For every $\|g\|\le1$ the active tests imply
\[
 \begin{aligned}
     |Q_0g|=1 &\ \Longrightarrow\ |\varphi(g)|\le\rho,\\
     |Q_jg|=1 &\ \Longrightarrow\ |\varphi(g)|\le0.58\quad (j=1,2).
 \end{aligned}                                                     \tag{2}
\]
For the second implication use $|\varphi(g)|\,|Q_j Sf|=|\varphi(f)|\,|Q_j Sg|\le\rho$.

Take constant-interval elements $G,H$ with identical means on both blocks given respectively by
\[
    G=(0,1,0.115(1,-1,-1,-1,-1)),\qquad H=(0,1,0).
\]
Their base norms are $1.115,1$. Their difference divided by $0.115$ is a unit pure cube element with active zeroth observation. Thus $|\varphi(G)-\varphi(H)|\le0.115\rho<0.056$.

After replacing $f$ by $-f$ if necessary, let $F=\varphi(f)>0.9999$. Put $p_i=Q_i f$, $P=\max(p_1,p_2)$ and $d=1.115\rho=0.5422245$. All $|p_i|<1$. We prove
\[
                           \varphi(G)<-d p_0 .                       \tag{3}
\]
Assume the reverse inequality. Along $f+\tau G$ the base norm is at most $1+1.115\tau$ for $\tau\ge0$. The slopes of the isolated values are $A+0.115$, $1.615$ twice and $-0.115$ twice. Put $\tau_0=(1-p_0)/(A-1)$. If $P+0.5\tau_0\le1$, then $f+\tau_0 G$ divided by the base bound has norm one with row zero active. By (2)
\[
       (A-1)(F-\rho)\le d(1-p_0)(1+p_0)\le d ,
\]
contradicting $1.0564(0.9999-\rho)>d$.

Otherwise put $\tau=(1-P)/0.73$. We have
\[
       0<\tau<\frac{0.5}{0.73\cdot1.0564}(1-p_0)<0.649(1-p_0).
\]
Along $f+\tau H$ the base norm is bounded by $1+\tau$. The slopes are $A,1.73,1.73,0,0$. The zeroth value is at most $1+\tau$ by the last bound on $\tau$ and $A-1\le1.057$. One of the next two rows equals $1+\tau$. All lower bounds by $-(1+\tau)$ hold as well. Using (2) on the normalized element gives $F+\tau\varphi(H)\le0.58(1+\tau)$. We also have $\varphi(H)\ge-dp_0-0.056$. Hence
\[
  0.4199 < F-0.58
      \le 0.649(1-p_0)(0.636+dp_0)
      \le 0.649\frac{(0.636+d)^2}{4d}<0.416 .
\]
This proves (3). Applying the same argument to $-f,-\varphi$ reverses (3), a contradiction. In particular $n_1(X_{A,1})\ge0.4863$.

## 5. Interpolation, attainment and verification

For fixed $A$, changing $t$ only changes the isolated values. Between parameters $t,t'$ the map fixing the forty interval functions and recomputing the five isolated values, and its inverse, both have norm at most $1+0.26|t-t'|$. Indeed the change in each row is bounded by $|t-t'|(0.058|x|+0.26|z|)$. Continuity of the rank-one numerical index under equivalent renormings therefore applies. The Lean proof uses the following explicit bound for any isomorphism with product of norm and inverse norm bounded by $D\ge1$, valid for every $h>0$.
\[
       |n_1(X)-n_1(Y)|
       \le D(D-1)/h + D^2-1+2D^2h .
\]
It follows by conjugating a norm-one rank-one operator and applying the two-sided small-step norm estimate in [NumericalThreshold](NumericalThreshold.md). Letting first $D$ approach one and then $h$ approach zero proves continuity.

For $r$ in (1) take $A=1/r-\delta$. We have $n_1(X_{A,0})=r$, $n_1(X_{A,1})\ge0.4863$, and $n(X_{A,t})=r$ throughout. The intermediate value theorem gives the desired $t$ for each $s$. The minimum for rank one is attained by [NumericalCompression](NumericalCompression.md). Conjugation by the isometry onto the full affine space preserves norms, numerical radii, ranks and the identity $T^3=0$.

[**NumericalRankContinuity**](../Lean/NumericalRankContinuity.lean) proves continuity and the quantitative distortion bound. [**NumericalFamilyLine**](../Lean/NumericalFamilyLine.lean) and [**NumericalFamilyIndex**](../Lean/NumericalFamilyIndex.lean) prove the constant ordinary index. [**NumericalFamilyRay**](../Lean/NumericalFamilyRay.lean) and [**NumericalFamilyGap**](../Lean/NumericalFamilyGap.lean) prove Section 4. In [**NumericalFamilyPath**](../Lean/NumericalFamilyPath.lean) the theorem **Family.rank_profile** combines (1) with the geometric profile, and **Family.interior_joint** proves nonempty interior. The theorem **Family.rank_profile_attained** in [**NumericalFamilyWitness**](../Lean/NumericalFamilyWitness.lean) adds both minimizing operators on the actual continuous affine space.
