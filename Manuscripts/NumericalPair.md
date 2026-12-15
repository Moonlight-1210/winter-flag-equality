# Two scalar observations and a sharp numerical-radius constant

*15 December 2026. The rational bracket and the witness below have complete Lean proofs. The final characterization by a polynomial critical point is a paper argument.*

Use the hypotheses of [NumericalEnvelope](NumericalEnvelope.md), Section 1, with exactly two observations. Let $c_2$ be the best universal constant in $v(T)\ge c_2\|T\|$ under $\|RT\|\le v(T)$. The following bounds also hold for the infimum of numerical indices of nonzero spaces satisfying the base estimate for every operator.
\[
 \frac{10^{15}}{2116840251653243}\le c_2
 \le\frac{5\cdot10^{14}}{1058420125826621}.
\]
The gap is **less than $2.5\cdot10^{-16}$**. The lower bound holds for arbitrary real normed spaces. The example is a real Banach space. See [NumericalPairBound](../Lean/NumericalPairBound.lean) and [NumericalPairSharp](../Lean/NumericalPairSharp.lean). The value is about $0.47240220381250045$. This addresses two observations only.

## The second iterate

Normalize $v(T),\|RT\|\le1$, $\|T\|\le1+9/8$. Write $y=Tx$, $\|x\|\le1$, and interchange and orient the functionals so that
\[
 fy=1+a\ge gy=1+b\ge0,\qquad fx=m,\quad gx=-n,\quad n\ge0.
\]
One may replace $(T,x)$ by $(-T,-x)$ to obtain the last sign. We study $1.11684\le a\le9/8$.

For $\|Rz\|\le H$, $L=fz-H>0$, $gz\ge-H$ and $d,r\ge0$, assume
\[
 gz-H\le 2d+Lr,\qquad (1\mp fx)r\le1\mp gx .
\]
Then $La\le(H+d)(1-m^2)$. For an exact cube lift $w$ of $(1,-1)$, put $z'=z+dw$. Test $T$ on $\pm Lx+(1\mp m)z'$ where $f$ attains the norm, and eliminate $fTz'$ as in [NumericalEnvelope](NumericalEnvelope.md), Section 2. For approximate lifts replace $d$ by $d+(1+r)\varepsilon$ and approximate the two signs to within $\varepsilon/(d+(1+r)\varepsilon)$. The resulting excess is at least $L-\varepsilon$. Pass to the limit. [NumericalPairChord](../Lean/NumericalPairChord.lean) verifies both endpoint tests.

Take $z=y$, $H=1$, $r=(1-n)/(1+|m|)$ and $2d=\max(0,b-ar)$. This gives $|m|\le9/20$ and $|m|<n$. Indeed $a^2\le(25/16)(1-m^2)$, and $n\le|m|$ would imply $a^2\le(25/16)(1-m^2)-.555(1-|m|)^2$, impossible by completing the square. Also $b>.49$, so $n<1$ by testing $g$ if saturated. Repeating with $r=(1-n)/(1+m)$ yields
\[
 b\ge B=\frac{2a^2}{1-m^2}-2+\frac{a(1-n)}{1+m}
 \ge .494+1.03(1-n).
\]
The elementary estimates are in [NumericalPairScalar](../Lean/NumericalPairScalar.lean).

Single endpoint tests at $a x+(1-m)y$ and $-b x+(1-n)y$ give
\[
 fTy\le1-a^2/(1-m),\qquad gTy\ge b^2/(1-n)-1.
\]
The other functional is controlled respectively by $b(1-m)\le a(1+n)$ and $a(1-n)\le b(1+m)$. For $.24\le t\le.25$ put $z=T(x+ty)$. Since $\|x+ty\|\le1+t=H$, we have $\|Rz\|\le H$. Further
\[
 gz-H\ge L_0=B+t(B^2/(1-n)-2),\qquad
 -H\le fz\le H+a-ta^2/(1-m).
\]
Here the lower bound on $fz$ follows from $\|T\|^2\le(17/8)^2$. The elementary strict estimate $L_0 B>(1+t)(1-n^2)$ is [NumericalPairScalar](../Lean/NumericalPairScalar.lean), theorem `strict_second`. Apply the chord with $g$ first, $r=(1-m)/(1+n)$ and $2d=\max(0,a-ta^2/(1-m)-L_0r)$. The strict estimate excludes $d=0$. Consequently
\[
 L_0\big(B+(1-m)(1-n)/2\big)
 \le \big(1+t+(a-ta^2/(1-m))/2\big)(1-n^2). \tag{1}
\]
This step is [NumericalPairIteration](../Lean/NumericalPairIteration.lean).

## A polynomial certificate

Set $u=B/(1-n)$, $S=2(a^2+m^2-1)$, $L=u(1-m^2)-a(1-m)$. Then $L(1-n)=S$, and (1) becomes $P(a,m,u,t)\le0$, where
\[
 P=S(1-m)u(1+tu)(u+(1-m)/2)
 -2t(1-m)L(u+(1-m)/2)
 -(2L-S)((1+t+a/2)(1-m)-ta^2/2).
\]
For $a=1.116840251653243$ and $t=.246683205157$, [NumericalPairCertificate](../Lean/NumericalPairCertificate.lean) proves $P>0$ for $|m|\le.45$, $u\ge1$ by expanding in $m-.069578904429$ and $u-2.527604834305$ and checking a quadratic determinant. Thus $\|T\|\le1+a$. Otherwise choose $x$ witnessing a larger output and shrink it to equality. Rescaling as in [NumericalEnvelope](NumericalEnvelope.md), Section 3, gives the claimed lower bound.

For the upper bound use the two-row construction in Section 4 of that note, with the exact rational coefficients of [NumericalPairSharp](../Lean/NumericalPairSharp.lean). Both support inequalities are checked there. The norm-one transfer has radius $5\cdot10^{14}/1058420125826621$.

## Exact characterization on paper

Let $(a_*,m_*,u_*,t_*)$ be the zero of $F=(P,P_m,P_u,P_t)$ in the closed sup-norm ball of radius $10^{-15}$ about
\[
 z=(1.116840251653242899,\ .069578904428813391,\
 2.527604834304692371,\ .246683205157184776).
\]
Then $c_2=(1+a_*)^{-1}$. Here are details for checking the characterization independently of the rational Lean bounds.

1. Direct rational substitution gives $\|F(z)\|_\infty<5\cdot10^{-17}$, $-6151<\det J<-6149$ and $\|J^{-1}\|_\infty<4$ for $J=DF(z)$, using the maximum absolute row sum. Each component of $F$ has degree at most seven and sum of absolute coefficients at most 192. Thus the derivative is Lipschitz on the indicated ball with constant at most $192\cdot42\cdot3^5$. The map $x\mapsto x-J^{-1}F(x)$ is a contraction of the ball into itself.
2. At $a_*,t_*$, put $w=m-m_*$, $v=u-u_*$. The expansion of $P$ has zero constant and linear terms. For $u\ge1$ it is bounded below by $A(w)w^2+B_1(w)wv+C(w)v^2$. Obtain $A$ from the terms of degree zero in $v$, $B_1$ from degree one and $C$ by adding $1-u_*$ times the cubic coefficient to the quadratic coefficient in $v$. This is valid because the cubic coefficient is $S(1-m)t_*\ge0$. For direct interval checking, the coefficients in ascending order of $A$ and $4(A-1)(C-.02)-B_1^2$ lie within $.001$ of
\[
 (37.376,-45.046,4.727),\quad
 (99.122,-294.234,386.181,-355.258,176.467,-6.669,-1.554).
\]
Both polynomials are positive for $-1\le w\le.381$, with $A>1$. In the second one the terms of degree at least four have nonnegative sum, and combining the quadratic and cubic terms leaves at least $250w^2$. Hence the only zero is $(m_*,u_*)$. For feasible points $u<12$ by $b^2/(1-n)\le1+(17/8)^2$ and $b>.494$. Since $P_a>61$ at the zero, compactness gives strict positivity for all sufficiently small increases in $a$. The same shrinking argument proves the lower bound at $a_*$.
3. For attainment use the same support construction, omitting stars and setting $1-n=S/L$, $b=u(1-n)$, $h=a^2/(1-m)-1$, $g=b^2/(1-n)-1$, $d=1-u(g-1)$. Take rows $(m,1+a,-h,-d,1)$ and $(-n,1+b,g,-d,-1)$. Use upper multipliers $a/(1-m),u$ and lower multipliers $\lambda_0=(a+1-n)/(1+m)$, $\lambda_1=(b+1-m)/(1+n)$. Since $P=P_t=0$, equality in (1) holds identically in $t$. The constant and linear coefficients give $g=1+a-\lambda_1 b$ and $(u+\lambda_1)(g-1)=1-h$. The definition of $B$ gives $h=1+b-\lambda_0 a$. These identities give the first two support coordinates in both rows, and $d=h+\lambda_1(g-1)$ gives the third in the second row. The remaining two inequalities in the first row have slack greater than $.2$ by substitution from the root enclosure. Thus the transfer attains the asserted constant.
