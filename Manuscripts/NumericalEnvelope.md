# A recursive numerical-radius inequality for simultaneous observations

*15 December 2026. The lower bound and the rational inequalities in Sections 1–3 have complete Lean proofs. The comparison operator is discussed in [NumericalThreshold](NumericalThreshold.md), Section 6.*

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
In particular if the hypothesis holds for every $T$, then the numerical index satisfies $n(X)\ge25000/53021=0.47151128\ldots$. [NumericalExactFive](../Lean/NumericalExactFive.lean) gives a five-observation space with $n(X)=700000/1475007=0.47457401\ldots$. We do not know the sharp universal constant.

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
