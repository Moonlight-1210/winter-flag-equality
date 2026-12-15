# A recursive numerical-radius inequality for simultaneous observations

*15 December 2026. Sections 1–5 have Lean proofs. The sharp constant remains open.*

## 1. Result

Let $X$ be a nonzero real normed space, $R:X\to Z$ a bounded real linear operator, and $q_i\in X^*$ for $i$ in any set $I$. Assume
\[
 \|x\|\le c\ \Longleftrightarrow\
 \|Rx\|\le c\ \text{ and }\ |q_i x|\le c\quad(i\in I),
 \qquad \overline{q(B_X)}=[-1,1]^I
\]
where the closure is for the supremum norm. We use closed unit balls. The numerical radius is
\[
 v(T)=\sup_{\|x\|=\|f\|=f(x)=1}|f(Tx)|.
\]

**Theorem.** Every bounded endomorphism $T$ of $X$ with $\|RT\|\le v(T)$ satisfies
\[
              v(T)\ \ge\ \frac{25000}{53021}\,\|T\|.
\]
In particular if the hypothesis holds for every $T$, then the numerical index satisfies $n(X)\ge25000/53021=0.47151128\ldots$. Section 4 gives a two-observation space with $n(X)\le2000000/4233679=0.47240237\ldots$. Section 5 uses its coefficients to construct compact convex sets with prescribed numerical index on the full space of continuous affine functions.

The estimate allows infinitely many scalar observations. The index set need not carry a topology. The proof only uses norming pairs at points forced to be on a supporting hyperplane. It never assumes attainment of an operator norm.

## 2. A two-sided test

Normalize provisionally by $v(T)\le1$ and $\|RT\|\le1$. Fix $x\in B_X$ and put
\[
      m_i=|q_i x|,\qquad a_i=|q_i(Tx)|-1 .
\]
Here $a_i$ may be negative. Pick $i$ with $a=a_i>0$, put $m=m_i$ and $k=a/(1+m)$. If $d\ge0$ satisfies
\[
      a_j\le 2d+k(1-m_j)\qquad(j\in I),
\]
then
\[
      a^2\le(1+d)(1-m^2),\qquad
      (1+m)k^2\le (1-m)(1+d).                         \tag{1}
\]

**Proof.** Reverse $x$ if necessary so that $q_i(Tx)=1+a$. First take $z\in X$ and $H\ge0$ with $\|Rz\|\le H$ and $L=q_i z-H>0$. Suppose
\[
    (1+m)(|q_j z|-H)\le L(1-m_j) \qquad (j\ne i).      \tag{2}
\]
Write $u=q_i x$. For $w_\pm=\pm Lx+(1\mp u)z$, the norm of the base component is at most $L+(1\mp u)H=q_i w_\pm$. The same holds for each remaining component by (2). Hence $q_i$ attains the norm at both $w_\pm$. Testing $T$ gives
\[
   |\pm L(1+a)+(1\mp u)q_i(Tz)|\le L+(1\mp u)H.
\]
Multiply the upper inequality for the positive sign by $1+u$ and the lower inequality for the negative sign by $1-u$. Subtracting eliminates $q_i(Tz)$ and gives $La\le H(1-m^2)$.

Let $0<\varepsilon<\min(a,1)$. Use the cube hypothesis to choose $g\in B_X$ so that the values $q_j g$ are within $\varepsilon/(d+\varepsilon)$ of $1$ at $i$ and of $-\operatorname{sign}(q_j(Tx))$ elsewhere, with either sign allowed at zero. Put
\[
      z=Tx+(d+\varepsilon)g,\qquad H=1+d+\varepsilon .
\]
Then $\|Rz\|\le H$ and $L\ge a-\varepsilon$. For $j\ne i$,
\[
      |q_j z|\le
      \max\{d+\varepsilon,\ |q_j(Tx)|-d\}
      \le 1+d+k(1-m_j).
\]
Indeed in the case of overshoot the first bound uses $|q_j g|\le1$, and otherwise the error in approximating the prescribed sign is at most $\varepsilon$ after multiplication by $d+\varepsilon$. It follows that
\[
 (1+m)(|q_j z|-H)\le a(1-m_j)-(1+m)\varepsilon
                  \le (a-\varepsilon)(1-m_j).
\]
Thus (2) holds. Letting $\varepsilon$ decrease to zero in $(a-\varepsilon)a\le(1+d+\varepsilon)(1-m^2)$ proves (1). See [NumericalEnvelope](../Lean/NumericalEnvelope.lean).

## 3. A finite verification principle

Let $P$ be nonnegative and piecewise affine on $[0,K]$, including both endpoints as nodes. At each node $u$, writing $v=P(u)$, assume
\[
    \left(1+\frac{P(k)}2\right)(2k-v)\le(2u+v)k^2
                \qquad (0\le k\le K).                 \tag{3}
\]
If $P(0)<K$, then every operator in the theorem has $\|T\|\le (1+P(0))v(T)$.

To prove this, retain the provisional normalization and assume in addition $\|T\|\le1+K$. Suppose for a fixed $x\in B_X$ that some $\delta\ge0$ satisfies
\[
       a_j\le P(u)+\delta+u(1-m_j)
          \qquad (j\in I,\ u\text{ a node}).          \tag{4}
\]
The same inequality holds at every intermediate $u$ by linear interpolation. Choose any $i$ with $a_i>0$. For its associated $k=a_i/(1+m_i)\le K$ apply (1) with $2d=P(k)+\delta$. Write $H=1+P(k)/2$ and $H'=H+\delta/2$. This gives
\[
 (1+m_i)(H'+k^2)\le 2H',\qquad
 a_i-u(1-m_i)\le\frac{2kH'-2uk^2}{H'+k^2}.
\]
The fraction is at most $v+\delta/2$. Indeed
\[
 H'(2k-v-\delta/2)-(2u+v+\delta/2)k^2
 \le \tfrac\delta2(2k-v-H-k^2-\delta/2)\le0
\]
by (3) and $2k\le 1+k^2$. This proves (4) with $\delta/2$, including the trivial case $a_i\le0$. Start with $\delta=K$, iterate and pass to the limit. At $u=0$ we conclude $\|T\|\le1+P(0)$.

Finally take a norm-one operator with $\|RT\|\le v(T)$. If $(1+P(0))v(T)<1$, multiply the operator by a number slightly larger than $1+P(0)$ and at most $1+K$, retaining radius at most one. This contradicts the provisional bound. The argument is formalized in [NumericalIteration](../Lean/NumericalIteration.lean).

For the theorem take $K=9/8$ and use the following rational data.

| $u$ | $0$ | $1/2$ | $7/10$ | $21/20$ | $9/8$ |
|---|---:|---:|---:|---:|---:|
| $10^5P(u)$ | 112084 | 75318 | 65383 | 52366 | 50197 |

There are twenty quadratic inequalities in (3). For a direct arithmetic check, write $1+P(k)/2=A-Bk$ on a given interval. The difference between the right and left sides of (3) is
\[
     Q(k)=(2u+v+2B)k^2-(2A+Bv)k+Av .
\]
In each entry of the following table take $h$ equal to the entry divided by $10^6$. The linear polynomial $Q(k)-(2u+v+2B)(k-h)^2$ is positive at the two endpoints of the indicated interval. This proves nonnegativity throughout that interval.

| Interval for $k$ | $u=0$ | $u=1/2$ | $u=7/10$ | $u=21/20$ | $u=9/8$ |
|---|---:|---:|---:|---:|---:|
| $[0,1/2]$ | 500000 | 500000 | 500000 | 493211 | 473920 |
| $[1/2,7/10]$ | 700000 | 700000 | 620241 | 501796 | 500000 |
| $[7/10,21/20]$ | 1045918 | 718610 | 700000 | 700000 | 700000 |
| $[21/20,9/8]$ | 1060039 | 1050000 | 1050000 | 1050000 | 1050000 |

Since $1/(1+P(0))=25000/53021$, this proves the theorem. The exact rational verification on all twenty intervals is in [NumericalGrid](../Lean/NumericalGrid.lean), including the norm-one operator and numerical-index versions. The decimal approximations play no part in the certificate.

## 4. Two observations suffice

Write
\[
             B=\frac{4233679}{2000000},\qquad
             \rho=B^{-1}=0.47240237155\ldots.
\]
We give a real Banach space satisfying the hypotheses of Section 1 for every operator, using only two observations. On it a norm-one operator has numerical radius exactly $\rho$. Thus the best universal constant lies in
\[
                 [25000/53021,\ 2000000/4233679].
\]
Here the upper endpoint is a witnessed radius. Equality of this radius with the numerical index of the constructed space is open in this note. In contrast, a single observation forces numerical index at least $1/2$ by the scalar argument in [NumericalIndex](NumericalIndex.md), Section 1.

Let $I$ be a nonempty finite index set. Take
\[
   Y=\mathbb R\oplus_1\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^I,
   \qquad u=(x,y,z,w).
\]
For a row $p_i=(m_i,b_i,h_i,d_i,s_i)$ and a map $i\mapsto j(i)$ in $I$ define
\[
 \begin{split}
   q_i u &= m_i x+b_i y+h_i z+w_i,\\
   S u &= (0,x,y, (d_i z-s_i w_{j(i)})_{i\in I}).
 \end{split}
\]
The scalar $s_i$ is a sign. Require $|m_i|,|d_i|\le1$, $|b_i|,|h_i|\le B$ and $b_i=B$ for at least one row, with $B\ge1$. Then $S$ is a contraction in $Y$ and $|q_i S u|\le B\|u\|$. At $u=(1,0,0,0)$ one has $\|u\|=\|Su\|=1$, $\max_i|q_i u|\le1$ and $\max_i|q_i S u|=B$. Also $q(B_Y)$ contains the cube, by taking $x=y=z=0$.

**Two support inequalities.** Write $P_i=(m_i,b_i,h_i)$ and $D_i=(b_i,h_i,d_i)$. Suppose that, for each row and $j=j(i)$, there are $a_i,l_i\ge0$ with
\[
   \|s_iD_i+a_iP_i\|_\infty\le1+a_i,\qquad
   \|-s_iD_i-P_j+l_iP_i\|_\infty\le l_i .             \tag{5}
\]
If $u\in B_Y$, all $|q_k u|\le1$ and $q_i u=1$, then
\[
 \begin{split}
  s_i q_i S u+a_i q_i u
     &= (s_iD_i+a_iP_i)\cdot(x,y,z)-w_j+a_i w_i\le1+a_i,\\
  -s_i q_i S u-q_j u+l_i q_i u
     &=(-s_iD_i-P_j+l_iP_i)\cdot(x,y,z)+l_iw_i\le l_i .
 \end{split}
\]
The cancellation of $w_j$ in the second line uses the signed action of $S$ on the cube. These inequalities give $|q_i S u|\le1$. Negating $u$ covers $q_i u=-1$.

Take $I=\{0,1\}$, with $j$ interchanging the two indices. The decimals in this table are exact terminating rationals.

| $i$ | $m_i$ | $b_i$ | $h_i$ | $d_i$ | $s_i$ | $a_i$ | $l_i$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0.07 | 2.1168395 | −0.3412157 | −0.53871 | 1 | 1.20090272 | 1.36322386 |
| 1 | −0.65819 | 1.86371835 | 1.1825267 | −0.53871 | −1 | 2.5268961 | 1.08173271 |

Direct substitution verifies (5). For example, the first component of the first inequality in row 1 has slack $0.000000005941$. [NumericalTwoRows](../Lean/NumericalTwoRows.lean) checks all twelve scalar inequalities with rational arithmetic.

**Transfer.** Let $X$ consist of convergent $Y$-valued sequences, with
\[
       \|f\|_X=\max\{\sup_n\|f_n\|,\ \max_i|q_i(\lim f)|\}.
\]
Take $R$ to be the inclusion into the ordinary space of convergent sequences and $Q_i f=q_i(\lim f)$. This is a Banach space. The observation map sends $B_X$ onto the cube. The base estimate $\|RA\|\le v(A)$ holds for every bounded endomorphism $A$ of $X$. Indeed the cube has a norming family of functionals for which the closed ball is the convex hull of the two opposite saturated faces. Taking an $\ell_1$ sum with a scalar preserves this property, by adjoining either choice of sign of the scalar coefficient. In $X$ each one-coordinate evaluation of such a functional has the same property, since one can alter that entry alone while keeping all other terms and the limit fixed. Apply the numerical-radius estimate at saturated points and take the supremum over coordinates. See [NumericalSequence](../Lean/NumericalSequence.lean) and [NumericalDiamond](../Lean/NumericalDiamond.lean).

Let $C$ denote constant sequences and $T f=C(\rho S(\lim f))$. The vector above gives $\|T\|=1$ and $\|RT\|=\rho$. At points with $|Q_i f|=1$ in $B_X$ we have $|Q_iTf|\le\rho$ by (5). These active-coordinate bounds and $\|RT\|\le\rho$ yield $v(T)\le\rho$ by the finite maximum norm lemma in [NumericalActive](../Lean/NumericalActive.lean). The base estimate gives the reverse inequality. The general support and transfer arguments are formalized in [NumericalFourth](../Lean/NumericalFourth.lean). The two-row instance and the exact radius appear in [NumericalTwoRows](../Lean/NumericalTwoRows.lean) as `radius_exact` and `two_rows`.

## 5. A common affine realization above the two-row bound

**Theorem.** For every $\rho<r\le1$ there is a compact metrizable convex set $K$ with $n(A(K))=r$. Its extreme boundary is homeomorphic to the disjoint union of **thirty-two closed intervals and two isolated points**. It is affinely independent. The convex hulls of finite subsets of this boundary, including the empty set, form exactly the finite-dimensional faces. Each nonempty one is an exposed simplex and a continuous affine retract.

Use the two rows of Section 4. Embed $Y$ isometrically in $\ell_\infty^{16}$ by all coordinates
\[
                \pm x\pm y\pm z + w_i
\]
with independent signs. Two copies give an isometric embedding of $Y\oplus_\infty Y$ in $\ell_\infty^{32}$. On the indicated boundary take continuous functions whose thirty-two interval means lie in this embedded space, say with coordinates $(u,v)\in Y\oplus_\infty Y$. Write $W_i u=w_i$ for the cube coordinate. Impose the two isolated values
\[
        q_i u+\delta(W_i u-W_i v).                     \tag{6}
\]
At $\delta=0$ use the finite map $(u,v)\mapsto(\rho Su,\rho Su)$ and take constant functions on every output interval. The scalar tests at the isolated points are exactly the ones from Section 4, and the norm of the output on the intervals is at most $\rho$. The same witness gives norm one, so [NumericalMeanGraph](../Lean/NumericalMeanGraph.lean) yields index at most $\rho$.

Fix $\rho<r<1$. By continuity under changing the isolated values, some $\delta>0$ gives index strictly below $r$. Next interpolate linearly between $W_i u$ and (6), using $0\le t\le1$. At $t=0$ the isolated coordinates are redundant and the base estimate gives index one. Hence some $t>0$ realizes $r$. Both continuity arguments concern genuine mean graphs in the supremum norm. They use [NumericalMeanPath](../Lean/NumericalMeanPath.lean) and [NumericalTwoMean](../Lean/NumericalTwoMean.lean).

At this positive parameter the system is unital. Any prescribed cube vector $b$ at the isolated points is obtained by taking the two cube components of the means equal to $\pm b/(1+2t\delta)$ and setting the three scalar entries of each block to zero. All interval means then have absolute value strictly less than one, so finite interpolation with strict inequalities off the prescribed set follows. This is why one can approach the non-strict graph at $\delta=0$ without requiring it to have the asserted boundary.

The state-space and positive partition arguments in [NumericalThreshold](NumericalThreshold.md), Sections 4 and 7, now apply. On the cube subspace the isolated values are $(1+t\delta)W_i u-t\delta W_i v$, so those same positive partitions give affine retractions. For $r=1$ use the full space of continuous functions on the common boundary. The theorem, including the identification with the whole space $A(K)$, is `Winter.Numerical.TwoRows.realization_with_retractions` in [NumericalTwoStates](../Lean/NumericalTwoStates.lean). The left endpoint is excluded in this realization.
