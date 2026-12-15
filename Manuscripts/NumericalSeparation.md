# The exact index and a rank-two minimum for the five-observation spaces

*Research draft, 15 December 2026. This note sharpens [NumericalFive](NumericalFive.md) and its mean-space counterpart in [ThresholdFaces](ThresholdFaces.md). All numerical statements in the theorem below are formalized in Lean.*

## 1. Statement

Let $Y=\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^5$. In coordinates $(a,b,w)$ use
\[
 q_0=A b+w_0,\quad q_{1,\sigma}=\sigma C_1 a+B_1 b+w_{1,\sigma},\quad
 q_{2,\sigma}=\sigma C_2 a+B_2 b+w_{2,\sigma},
\]
where
\[
 A=59/28,\quad (B_1,C_1)=(58/33,29/40),\qquad
 (B_2,C_2)=(15/11,14/15),\quad \sigma\in\{1,-1\}.
\]
Let $X_{\rm seq}$ be the convergent sequence model of [NumericalFive, Section 3](NumericalFive.md). Let $X_{\rm av}$ be the forty-interval mean model of [ThresholdFaces, Section 2](ThresholdFaces.md) with $s=1$, $k=2$ and $\delta=10^{-5}$. In both cases the norm is
\[
        \|x\|=\max\{\|R x\|,\max_i |Q_i x|\}.
\]
The first term is the ordinary supremum over sequence entries or interval copies. For sequences $Q_i x=q_i(Lx)$ where $Lx$ is the limit. For means write $Lx=(y_L,y_H)$, $y_U=(a_U,b_U,w_U)$ for the two encoded means. The additional observations are
\[
                Q_i x=q_i(y_L)+\delta(w_{L,i}-w_{H,i}).
\]
As before $n$ is the numerical index and $n_1$ is its restriction to rank-one operators.

**Theorem.** Both indices $n$ below are realized by norm-one operators $T$ of rank two with $T^3=0$. The inequalities are
\[
 \boxed{\begin{aligned}
 n(X_{\rm seq})&=\frac{28}{59}<\frac{239}{500}\le n_1(X_{\rm seq}),\\
 n(X_{\rm av})&=\frac{700000}{1475007}<\frac{239}{500}<n_1(X_{\rm av}).
 \end{aligned}}
\]
In particular the smallest possible rank of a minimizing operator is two. The proof shows that any norm-one operator of radius at most $239/500$ must have at least two independent functionals among $Q_0 T,Q_{1,+}T,Q_{1,-}T$.

The second equality improves the range in [ThresholdFaces](ThresholdFaces.md) to $[700000/1475007,50000/50001]$ with a fixed extension profile. In that family $n=n_1$ near the first endpoint of the parameter path, by [NumericalBudget](NumericalBudget.md). The strict inequality at $s=1$ occurs with the very same profile of admissible extension costs.

## 2. The exact ordinary indices

In both models $\|R T\|\le v(T)$ for every bounded operator $T$, and the bound on the finitely many active observations together with $\|R T\|$ determines $v(T)$. The proofs are in [NumericalFive](NumericalFive.md) and [NumericalCompression](NumericalCompression.md). The norm of every $q_i$ on $Y$ is at most $A$. Each perturbed row has norm at most $A+\delta$ on $Y\oplus_\infty Y$, because $1+\delta<A$ and only the $H$ coefficient contributes an additional $\delta$. Thus
\[
   \|T\|\le A v(T)\quad(X_{\rm seq}),\qquad
   \|T\|\le (A+\delta)v(T)\quad(X_{\rm av}).
\]
The first bound is attained by the sequence shift in [NumericalFive](NumericalFive.md).

For the second let $k=(A+\delta)^{-1}$, $h=(0,-1,1,-1,1)$ in the row order indicated above, and $e_0=(1,0,0,0,0)$. On input with first mean $(a,b,w)$ take the following two vectors as constant output means,
\[
                       (0,ka,kbh),\qquad
                       (0,0,kbh-kae_0).
\]
This defines an operator on $X_{\rm av}$. Both output means have norm at most $k$ on the unit ball. The isolated values are
\[
                 a,\qquad k(B_j a-\sigma b).
\]
All have modulus at most one and $a=1,b=0,w=0$ in both input means gives equality in row zero. The operator is nilpotent of order three. Its range has dimension at most two.

Set $\epsilon=1/50000$. Saturation of a perturbed input row implies the corresponding original row has modulus at least $1-\epsilon$ and all original rows have modulus at most $1+\epsilon$. At an active nonzero row the robust estimate in [NumericalFive, Section 2](NumericalFive.md) gives $|B_j a-\sigma b|\le1$. At row zero the same calculation gives the stronger $|a|\le k$. Indeed one has
\[
 |a|\le (A-1)|b|+\epsilon,\qquad
 (1+C_1)|a|+(1+B_1)|b|\le2+\epsilon .
\]
Eliminating $|b|$ gives
\[
 |a|\le\frac{(A-1)(2+\epsilon)+(1+B_1)\epsilon}
                  {(A-1)(1+C_1)+1+B_1}<k .
\]
Thus every active output has modulus at most $k$. This proves the second equality.

## 3. What a rank-one operator would force

Put $\rho=239/500$. Suppose $\|T\|=1$, $v(T)\le\rho$, and $Q_0T,Q_{1,+}T,Q_{1,-}T$ span at most one dimension. Choose $\|x\|<1$ with $\|Tx\|>999/1000$. The ordinary supremum of $Tx$ is at most $\rho$. Write $y=(a,b,w)$ for its limit or first mean. Then $\|y\|\le\rho$ and
\[
                         |Q_i Tx-q_i(y)|\le 1/50000.
\]
All nonzero rows have $|q_i(y)|\le B_1\rho<9/10$. Hence $f=Q_0T$ satisfies $|f(x)|>999/1000$, and $|q_0(y)|\ge499/500$. It follows that
\[
    |b|\ge\frac{499/500-\rho}{A-1},\qquad
    |q_{1,\sigma}(y)|\ge (B_1+1)|b|-\rho\ge102/125 .
\]
In particular $|Q_{1,\sigma}Tx|\ge163/200$.

On the unit ball of $X$ the corresponding active faces now satisfy
\[
 |Q_0 z|=1\Longrightarrow |f(z)|\le \rho,\qquad
 |Q_{1,\sigma} z|=1\Longrightarrow |f(z)|\le59/100.                \tag{1}
\]
The first is the radius test. For the second use collinearity to write
\[
         |f(z)|\,|Q_{1,\sigma}Tx|
          =|f(x)|\,|Q_{1,\sigma}Tz|\le\rho.
\]
The right-hand bound in (1) follows since $\rho/(163/200)<59/100$.

## 4. A two-direction contradiction

Any $y\in Y$ determines a constant element of $X$ with base norm $\|y\|$ and observations $q_i(y)$. In the mean model take the two means identical. In this copy put
\[
 G=(0,1,(1,-1,-1,-1,-1)/5),\qquad
 H=(0,1,(1,1,1,-1,-1)/5).
\]
The base norm of each is $6/5$. Their difference is one fifth of a difference of two pure cube vectors with row zero equal to one. Hence (1) gives
\[
                    |f(G)-f(H)|\le2\rho/5\le24/125.               \tag{2}
\]
Replace $x$ by $-x$ if necessary to make $F=f(x)>999/1000$. Put $p_i=Q_i x$ and $P=\max(p_{1,+},p_{1,-})$. All $|p_i|<1$. We claim
\[
                              f(G)<-\frac{23}{40}p_0.              \tag{3}
\]

For the first direction consider $x+tG$ with upper bound $1+6t/5$ on its base norm. Its observation slopes are $A+1/5$, $B_1-1/5$ twice and $B_2-1/5$ twice. They are positive and the last pair is less than $6/5$. Take $t_0=(1-p_0)/(A-1)$. If
\[
                  P+t_0(B_1-1/5)\le1+6t_0/5 ,
\]
then $x+t_0G$ divided by $1+6t_0/5$ has norm one and row zero equal to one. Thus $F+t_0 f(G)\le \rho(1+6t_0/5)$. If (3) failed this would give
\[
 (A-1)(F-\rho)\le (1-p_0)(6\rho/5+23p_0/40)
 \le(23/40)(1-p_0^2)\le23/40 ,
\]
contrary to $F>999/1000$.

In the remaining case take $t=(1-P)/(B_1-1)$. Failure of the preceding test implies
\[
       0<t<
       \frac{B_1-1-2/5}{(B_1-1)(A-1)}(1-p_0)
       <\frac{43}{100}(1-p_0)<t_0.
\]
The slopes along $H$ differ only in the first pair, where they equal $B_1+1/5$. The vector $x+tH$ divided by $1+6t/5$ has one of those two rows active. Equation (1) gives $F+t f(H)\le(59/100)(1+6t/5)$. If (3) failed, then (2) would imply
\[
 F-59/100
 \le t(9/10+23p_0/40)
 \le \frac{43}{100}(1-p_0)(9/10+23p_0/40)
 <409/1000 .
\]
The strict last inequality follows by completing the square about $p_0=-13/46$. This contradicts the choice of $F$, proving (3).

Apply (3) again with $(-x,-f)$ in place of $(x,f)$. Conditions (1) and (2) are unchanged and the resulting inequality contradicts (3). This establishes the collinearity obstruction. Every individual norm-one operator of rank one therefore has radius strictly larger than $\rho$. For the mean model [NumericalAttainment](../Lean/NumericalAttainment.lean) supplies a minimizing rank-one operator, which gives the strict inequality for its infimum as well.

## 5. Verification and scope

[NumericalExactFive](../Lean/NumericalExactFive.lean) gives **Five.sequence_exact** and **Five.exact_index_one**. [NumericalRay](../Lean/NumericalRay.lean) formalizes the two-direction argument and [NumericalSeparation](../Lean/NumericalSeparation.lean) gives the observed collinearity obstruction and **Five.separated**. In [NumericalRankTwo](../Lean/NumericalRankTwo.lean), **Five.sequence_rank_two** and **Five.mean_rank_two** each give the norm, optimal radius, vanishing third power and exact rank simultaneously. The theorem **Five.strict_rank_one** gives the strict bound for the mean model. The exact values of the rank-one indices are open here.

Examples with different ordinary and rank-one indices are classical. See [Chica, Martín and Merí](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf). The calculation here concerns explicit spaces with simultaneous observations, one of which has the affine extension properties in [ThresholdFaces](ThresholdFaces.md). No priority claim for a general separation is intended.
