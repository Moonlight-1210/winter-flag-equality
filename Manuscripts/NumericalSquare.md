# Square-zero minimizers for spaces of continuous affine functions

*Research draft, 15 December 2026. The model and the theorem below have Lean proofs. [NumericalFamilyPath](../Lean/NumericalFamilyPath.lean) studies a two-parameter deformation.*

## 1. The result

For a real Banach space $X$, write $v(T)$ for the supremum of $|f(Tx)|$ over $\|x\|=\|f\|=f(x)=1$. Write $n(X)$ for the infimum of $v(T)$ over norm-one operators, and $n_1(X)$ for the corresponding infimum restricted to rank one. For a compact convex set $K$, take $A(K)$ with its usual supremum norm.

**Theorem.** For each
\[
                  \frac{100000}{205701}\le r\le\frac{50000}{50001}
\]
there is a compact metrizable convex $K$ such that
\[
        n(A(K))=n_1(A(K))=r.
\]
There is a norm-one rank-one endomorphism $T$ of $A(K)$ with $T^2=0$ and $v(T)=r$. The same $K$ has all the properties below, with the indicated data independent of $r$.

1. The extreme boundary is homeomorphic to the disjoint union $\Omega$ of forty compact unit intervals and five isolated points. Its points are affinely independent. Every nonempty finite subset spans an exposed simplex face and a continuous affine retract. These exhaust all nonempty finite-dimensional faces.
2. Write $E_p$ for the five isolated points and the initial segment $[0,p]$ of every interval, $0\le p<1$. Their closed convex hulls $F_p$ form a strictly increasing family of exposed Bauer simplices. Each is affinely homeomorphic to the probability measures on $E_p$ with the weak topology, and is infinite-dimensional for $p>0$.
3. Given any real $M$, every unit-ball element of $A(F_p)$ has an extension of norm at most $M$ to $A(K)$ exactly when
\[
       M\ge 1,\qquad \kappa+p<(1-p)M,\qquad \kappa=\frac{50000}{50001}. \tag{1}
\]
The same criterion holds for a bounded linear right inverse of restriction of norm at most $M$. In particular the common infimum is $\max\{1,(\kappa+p)/(1-p)\}$, attained precisely for $p<1/100002$. For $p\ge1/100002$ one sign-valued datum already witnesses nonattainment.
4. A continuous affine retraction of $K$ onto $F_p$ exists exactly for $p<1/400008$.

The lower endpoint is less than $1/2$. Rank-one radii below $1/2$ are well known on general real Banach spaces. For instance [Chica, Martín and Merí, *Numerical radius of rank-one operators on Banach spaces*](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf) give the sharp universal bound $1/e$. The additional constraints here are the geometry of $K$, the common thresholds and exact joint attainment.

## 2. A class of function systems with the same thresholds

Let $Y=\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^5$. Put $\delta=10^{-5}$, so $\kappa=(1+2\delta)^{-1}$. Write $y=(x,z,w)\in Y$. For $\gamma\in\{-1,1\}^2$, $0\le i\le4$ define the isometry
\[
        D_0(y)_{\gamma i}=\gamma_1x+\gamma_2z+w_i.
\]
Use two copies $L,H$ and $D=D_0\oplus_\infty D_0$. Index the forty intervals by $(U,\gamma,i)$, $U=L,H$. Require their vector of Lebesgue means to be $D(y_L,y_H)$. Write $L_0 f=(y_L,y_H)$ for the recovered pair of means. On the isolated points impose
\[
       Q_i f=f(i)=q_i(y_L,y_H),\qquad
       q_i=(1+\delta)w_{L,i}-\delta w_{H,i}+\ell_i(x_L,z_L,x_H,z_H).
       \tag{2}
\]
Here the $\ell_i$ are linear, and $\ell_3=\ell_4=0$. In Lean these two conditions on the core and the last two rows are called **Good**. The space $X_q\subset C(\Omega)$ is closed and contains the constants. Denote restriction to the forty intervals by $R$. Then $\|L_0 f\|\le\|Rf\|$ and
\[
              \|f\|=\max\{\|Rf\|,\max_i |Q_i f|\}.
\]
Let $K_q$ be the weak-star compact state space of $X_q$. It is metrizable by separability. Evaluation identifies $X_q$ isometrically with all of $A(K_q)$, as in [NumericalThreshold, Section 4](NumericalThreshold.md). A pair of means produces an element of $X_q$ by taking the interval outputs constant with values given by $D$ and the isolated outputs as in (2).

We detail why the face assertions of Section 1 hold uniformly. Use [ThresholdFaces, Sections 3–5](ThresholdFaces.md) with four signs. All its interpolation and exposure constructions use zero scalar means. Thus the new linear forms in (2) vanish throughout those constructions. In particular arbitrary isolated values $v$ are produced by $w_L=\kappa v,w_H=-\kappa v$. A cutoff of integral $d>p$ arbitrarily close to $p$ produces a linear extension of norm at most $\max\{1,(\kappa+d)/(1-d)\}$. Strict interpolation at any finite collection of points gives the asserted exposure, simplex structure and finite-dimensional face classification. Positivity and preservation of the constant one can be imposed when $p<1/400008$ by the dominating probability construction there. This also gives all the finite retractions using arbitrarily small neighborhoods of the selected points.

For necessity in (1) prescribe value $1$ on all isolated points, $-1$ on each initial segment in $L$ and $1$ on those in $H$. By continuity, an extension of norm at most $M$ satisfies $w_{L,3}<(1-p)M-p$ and $-w_{H,3}<(1-p)M-p$, by averaging the four signs. The identity $1=(1+\delta)w_{L,3}-\delta w_{H,3}$ forces (1). This also proves the claim concerning one fixed datum.

For necessity of the retraction threshold suppose restriction has a positive unital right inverse, equivalently a continuous affine retraction exists. Represent the mean on interval $(U,\gamma,i)$ as a probability measure $\nu_{U,\gamma,i}$ on $E_p$. It has form $W_{U,i}+\gamma\cdot a_U$, with $a_U$ a pair of signed measures independent of $i$. The $W_{U,i}$ are probabilities and dominate $|\gamma\cdot a_U|$ on each Borel set by the sign inequalities. Consequently $W_U=W_{U,3}+W_{U,4}$ dominates every $\nu_{U,\gamma,i}$ with $i=3,4$. Let $B_U$ be the union of the eight initial segments indexed by $(U,\gamma,i)$ with $i=3,4$. The indicator of each such segment extends positively, equals one at the endpoint and therefore has integral strictly greater than $p$ on its own copy. Adding over these disjoint sets gives $W_U(B_U)>8p$. Since the last two rows have zero scalar parts,
\[
           (1+\delta)W_L-\delta W_H=\delta_3+\delta_4,
\]
where the right side consists of point masses. The sets $B_L,B_H$ are disjoint and contain no isolated point. Thus
\[
       2=W_H(E_p)\ge W_H(B_L)+W_H(B_H)
            >8p\left((1+\delta)/\delta+1\right).
\]
This is precisely $p<1/400008$.

## 3. An explicit rank-one operator

Write $A=r^{-1}-\delta$, so $1+\delta\le A\le 2.057$. Set $B=\min(A,1.47)$ and $C=0.778$. In (2) choose
\[
        \ell_0=A z_L,\quad \ell_1=Cx_L+Bz_L,\quad
        \ell_2=-Cx_L+Bz_L,\quad \ell_3=\ell_4=0.
\]
All terminating decimals in this note are exact rationals. Every $q_i$ has norm at most $A+\delta$ on $Y\oplus_\infty Y$, since the first-block norm is the maximum of its two scalar coefficients in modulus and $1+\delta$. The base estimate and active tests from [NumericalCompression](NumericalCompression.md) give, for every bounded operator $S$ on $X_q$,
\[
 v(S)=\max\left\{\|RS\|,\max_i\sup_{\|f\|\le1,\ |Q_i f|=1}|Q_i Sf|\right\}.
\]
In particular $\|S\|\le(A+\delta)v(S)$.

Let $e_0=(1,0,0,0,0)$. For input $f$ put $x=x_L$, $z=z_L$, and define $Tf$ as the constant-interval element with means
\[
                   rx\,\big((0,1,0),(0,0,-e_0)\big).
\]
Its base norm is $r|x|$. The isolated values are $x,rBx,rBx,0,0$. Hence $\|T\|\le1$. Equality follows on identical input means $(1,0,0)$ with constant intervals, since their isolated values have modulus at most $C$. The range has dimension one and $T^2=0$.

For $\|f\|\le1$ put $u=|x|$, $v=|z|$, $\epsilon=2\delta$. We have $u+v\le1$. On an active row, (2) implies
\[
                   u+v\le |\ell_i|+\epsilon.
\]
Indeed the remaining terms have modulus at most $(1+\delta)(1-u-v)+\delta$. On rows 1 and 2 this gives $(1-C)u\le0.47v+\epsilon$, whence $Bu\le1.47(0.47+\epsilon)/(1.47-C)<1$. On row 0 we have $u\le(A-1)v+\epsilon$. For $A\le1.47$ this gives $u\le0.47+\epsilon<r$. For $A>1.47$ the two input inequalities on rows 1 and 2 give $(1+C)u+2.47v\le2+\epsilon$. Eliminating $v$ yields
\[
          u\le\frac{1.057(2+\epsilon)+2.47\epsilon}
                    {1.057(1+C)+2.47}
               <\frac{100000}{205701}\le r.
\]
The last two output rows vanish. The active tests give $v(T)\le r$, proving the theorem by the lower bound and the isometry onto $A(K_q)$.

## 4. Formal verification

[**NumericalSquare**](../Lean/NumericalSquare.lean) proves the operator and both indices. The common class is defined in [**NumericalFiveFamily**](../Lean/NumericalFiveFamily.lean). [**NumericalFamilyProfile**](../Lean/NumericalFamilyProfile.lean) and [**NumericalFamilyRetract**](../Lean/NumericalFamilyRetract.lean) prove the exact thresholds. [**NumericalFamilyRealization**](../Lean/NumericalFamilyRealization.lean) packages the affine and numerical conclusions as **Family.Profile**. The combined statement **Square.affine_square_range** is in [**NumericalSquareStates**](../Lean/NumericalSquareStates.lean).
