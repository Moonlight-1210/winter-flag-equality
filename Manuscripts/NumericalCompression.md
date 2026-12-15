# A finite-dimensional formula for numerical indices of spaces defined by means

*Research draft, 15 December 2026. Real scalars throughout. The formulas also cover the rank-one numerical index. The final section specifies the formal scope.*

## 1. Main result

Let $M$ be a compact Hausdorff space carrying an atomless regular Borel probability $\mu$. Fix finite nonempty sets $I,J$, a nonzero real Banach space $Y$, a linear isometry $D:Y\to\ell_\infty^J$, and $q_i\in Y^*$ for $i\in I$. Thus $Y$ is finite dimensional. Let
\[
 X=\left\{x\in C(M,\mathbb R)^J:
          \left(\int_M x_j\,d\mu\right)_{j\in J}\in D(Y)\right\}.
\]
Write $Lx$ for the preimage of the means, $R x=(x_j)_j$ for the tuple in the usual supremum norm and $Q_i x=q_i(Lx)$. Give $X$ the equivalent norm
\[
              \|x\|=\max\left\{\|R x\|_\infty,\max_i|Q_i x|\right\}.
\]
Let $C y$ be the tuple of constant functions with values $(Dy)_j$. In particular $LC=I$. Put $p(y)=\|C y\|=\max(\|y\|,\max_i |q_i y|)$.

For a bounded operator $T$ on a real Banach space, let $v(T)$ be the supremum of $|f(Tx)|$ over all norm-one $x,f$ with $f(x)=1$. Write $n(X)$ for its infimum over operators of norm one and $n_{\le h}(X)$ for the same infimum restricted to rank at most $h$, where $h\ge1$ is an integer. In particular $n_{\le1}$ is the rank-one numerical index. This notation distinguishes operator rank from polynomial degree.

**Theorem.** For the space $X$ above, $n(X)$ and all $n_{\le h}(X)$ are given by minima in dimension at most $\dim Y+|J|$ on the input side and $\dim Y$ on the output side. Each of these indices is achieved by a norm-one operator of the form $C A P$ of rank at most $\dim Y$, and at most $h$ in the rank-restricted problem. Consequently
\[
     n(X)=n_{\le\dim Y}(X)
         = n_{\mathrm{finite\ rank}}(X)= n_{\mathrm{compact}}(X).
\]
The values depend only on $D$ and the rows $q_i$. For matrices with real algebraic entries, the indices are real algebraic numbers. With the sizes fixed their graphs are semialgebraic in the matrix entries on the admissible parameter set.

The assertion about attaining an index means that an operator with the prescribed norm and numerical radius exists. It does not require a single norming pair to realize that radius.

## 2. Two facts about the numerical radius

For every bounded operator $T$ on $X$,
\[
 v(T)=\max\left\{
       \|R T\|,\quad
       \sup_{\substack{\|x\|\le1,\ i\in I\\ |Q_i x|=1}} |Q_i T x|
      \right\}.                                                     \tag{1}
\]
Here and below an empty supremum of nonnegative tests is zero. The second term is at most $v(T)$ since any such $Q_i$ or its negative is norming at $x$. For the upper estimate fix a unit $x$ and let $r$ be the right side. For all sufficiently small $t>0$ one has $\|x\pm tTx\|\le1+tr$. Indeed the ordinary supremum part and active observations satisfy this bound for every $t\ge0$, and the finitely many other observations start with strict slack. Apply a norming functional of $x$.

For completeness fix $x$ in the open unit ball, a copy $j$ and a point $t_0$. By regularity and the null singleton, choose bumps $b_n$ with values in $[0,1]$, equal to one at $t_0$ and with $\int b_n\to0$. For each sign $\sigma=\pm1$, replace $x_j$ by
\[
       \sigma b_n+(1-b_n)(x_j+c_n^\sigma),
       \qquad
       c_n^\sigma=-\frac{\int b_n(\sigma-x_j)}{1-\int b_n}.
\]
For large $n$, $c_n^\sigma\to0$ and $\|x_j+c_n^\sigma\|\le1$. The modified inputs have unchanged means and lie in the unit ball. Evaluation at $t_0$ on copy $j$, multiplied by $\sigma$, is norming there. Choose the bumps supported where the oscillation of $x_j$ is at most $1/n$. Combine the two modified inputs with weights $(1\pm x_j(t_0))/2$. Their average differs from $x$ in norm by at most $1/n+\max_\pm|c_n^\pm|$. Testing at the fixed point and passing to the limit gives $|(Tx)_j(t_0)|\le v(T)$. This proves (1). The estimate is also proved in [NumericalMean](../Lean/NumericalMean.lean).

## 3. The finite-dimensional formula

Let $Z=\{z\in Y:p(z)\le1\}$ and $W=Y\times\mathbb R^J$. For $z\in Z$ put $m_j=(Dz)_j$ and $\theta_j=(1+m_j)/2$. The variable $(y,d)\in W$ represents two values on each copy,
\[
                  u_j^\pm=(Dy)_j+(\pm1-m_j)d_j.
\]
Their weighted average with weights $\theta_j,1-\theta_j$ is $(Dy)_j$, and $d_j=(u_j^+-u_j^-)/2$. Define a centrally symmetric polytope
\[
 K_z=\{(y,d):\ |u_j^\pm|\le1,\ |q_i y|\le1\quad(j\in J,i\in I)\}.
\]
Every such pair satisfies $\|y\|\le1$ and $\|d\|_\infty\le1$. The active set for row $i$ is
\[
 H_i(z)=\{(y,d)\in K_z:\ |q_i y|=1,\quad
           d_j=0\ \text{whenever } |(Dy)_j|=1\}.
\]
When all $|m_j|<1$ the last condition is automatic. When a weight is zero this condition matters even though $K_z$ still includes the unused slot.

For $A:W\to Y$ linear, put
\[
 N_z(A)=\max_{w\in K_z} p(Aw),\qquad
 V_z(A)=\max\left\{
        \max_{w\in K_z}\|Aw\|,\quad
        \sup_{i,\ w\in H_i(z)} |q_i(Aw)|
      \right\}.
\]
Then
\[
 \boxed{\displaystyle
 n_{\le h}(X)=
      \min_{\substack{z\in Z,\ N_z(A)=1\\\operatorname{rank} A\le h}}
      V_z(A).}                                                       \tag{2}
\]
Omit the rank condition for $n(X)$.

## 4. Turning a finite operator into an operator on continuous functions

For each $j$ with $0<\theta_j<1$, partition $M$ into Borel sets of probabilities $\theta_j,1-\theta_j$. Use their conditional means $u_j^\pm(x)$ of $x_j$. For $\theta_j=1$ use the full mean in the plus slot and evaluation at one fixed point of $\operatorname{supp}\mu$ in the minus slot. Interchange the slots if $\theta_j=0$. This defines the bounded linear map
\[
              P_z x=\big(Lx,((u_j^+(x)-u_j^-(x))/2)_j\big).
\]
It maps the unit ball into $K_z$. It maps the inputs with $|Q_i x|=1$ into $H_i(z)$ because a continuous function of modulus at most one with mean of modulus one is constant on the support of $\mu$.

We give the precise density statements. For two positive weights and prescribed $u^\pm\in[-1,1]$, approximate the indicator of the plus set in $L^1$ by continuous functions $b_n$ with values in $[0,1]$. Correct each integral to $\theta$ by mixing with the constant zero or one. The mixing coefficient tends to zero. The functions $u^-+(u^+-u^-)b_n$ have exactly the desired mean and their two conditional means converge to the required pair.

If one weight is zero, write $c$ for the required ordinary mean and $a$ for the required point evaluation. When $|c|<1$, choose a continuous bump $b$ equal to one at the specified point, valued in $[0,1]$ and with arbitrarily small integral $t$, using regularity and the null singleton. Then
\[
          a b+(1-b)(c-ta)/(1-t)
\]
has the required values and modulus at most one for sufficiently small $t$. When $|c|=1$, the constant $c$ suffices if $a=c$.

It follows that for each $w\in H_i(z)$ one can approximate $w$ by $P_z x$ with $x$ in the unit ball and $Lx=y$ exactly, hence with $|Q_i x|=1$. For general $w\in K_z$ first shrink $w$ by a factor tending to one from below to ensure $|(Dy)_j|<1$ on every copy. This explains why the active-set exception is imposed only in $H_i(z)$.

Now let $T=C A P_z$. The two density assertions and (1) give both equalities
\[
                       \|T\|=N_z(A),\qquad v(T)=V_z(A).             \tag{3}
\]
In particular an operator admissible on the right side of (2) produces a norm-one operator on $X$ with precisely the stated radius, of rank at most $\operatorname{rank} A$.

## 5. Compressing an arbitrary operator

Suppose $\|T\|=1$, $r=v(T)<1$. Choose $x$ with $\|x\|<1$ and $\|Tx\|>1-\varepsilon>r$. By (1), some $i$ satisfies $|Q_i Tx|>1-\varepsilon$. Set $z=Lx$ and define
\[
          (I_x(y,d))_j(t)=(Dy)_j+d_j\big(x_j(t)-(Dz)_j\big).
\]
This linear map sends $K_z$ into the unit ball of $X$. Indeed its values are convex combinations of $u_j^\pm$ with weights $(1\pm x_j(t))/2$, and its vector of means is $Dy$. Thus it sends $H_i(z)$ into the corresponding saturated set. The pair $(z,\mathbf1)$ belongs to $K_z$ and maps to $x$.

Take $A=L T I_x$. Its rank is at most the rank of $T$. Equation (1) gives $V_z(A)\le r$. Also
\[
              1-\varepsilon<|q_i A(z,\mathbf1)|\le N_z(A)\le1.
\]
For the last bound use $p(Lu)\le\|u\|$. Normalize $A$ by $N_z(A)$ and let $\varepsilon\downarrow0$. This proves the remaining inequality in (2) with an infimum. For $r=1$ use $V_z(A)\le N_z(A)$ for any nonzero rank-one $A$. Hence the unrestricted formula already uses operators of rank at most $\dim Y$.

## 6. Why a minimum exists

The family $K_z$ has a common neighborhood of zero, for instance $p(y)\le1/3$, $\|d\|_\infty\le1/3$. It is bounded uniformly. Thus all $A$ with $N_z(A)=1$ are bounded in a fixed operator norm. The function $N_z(A)$ is jointly continuous. Upper semicontinuity follows by passing maximizing pairs to convergent subsequences in the common bounded set. For lower semicontinuity first shrink a given pair in $K_z$ slightly towards zero. Its defining inequalities then hold strictly and persist under nearby parameters. Let the shrinkage tend to zero.

The function $V_z(A)$ is jointly lower semicontinuous. For the base term use the same shrinkage argument. For $w=(y,d)\in H_i(z)$ hold $y$ fixed and replace $d$ by $(1-\eta)d$, $0<\eta<1$. When $|(Dy)_j|<1$, the two inequalities on the corresponding slots now hold strictly. When $|(Dy)_j|=1$, the active-set condition forces $d_j=0$ so the inequalities persist for every nearby parameter. Thus the modified pair belongs to $H_i(z')$ for all sufficiently close $z'$. First pass to a limit in $(z',A')$, then let $\eta$ decrease to zero. This proves the required lower semicontinuity even though individual sets $H_i(z)$ need not be closed.

The normalized parameter space, with the optional rank restriction imposed by vanishing minors, is compact and nonempty. Lower semicontinuity gives the minimum and (3) gives the attaining operator.

## 7. Algebraicity and a threshold formulation

All constraints use only the ordered-field operations and quantifiers over finitely many real variables. For example $V_z(A)\le r$ is a universal condition on the displayed inequalities, with $\|Aw\|=\max_j |(D A w)_j|$. The constraint $N_z(A)=1$ consists of the corresponding bound and a witness to equality. Real closed field quantifier elimination gives the semialgebraicity and algebraicity assertions, without claiming a practical running time.

For $0\le c\le1$ one can test $c\le n(X)$ equivalently by requiring that for every $z$ with $\|z\|<1$ and $|q_i z|\le1$, every $A$ and every $r\ge0$,
\[
               V_z(A)\le r \quad\Longrightarrow\quad
               c\,|q_i A(z,\mathbf 1)|\le r \quad(i\in I).            \tag{4}
\]
The direct implication follows from (3). The reverse uses the almost norming input in Section 5, and the same proof works with the rank restriction. This avoids endpoint variables completely. For fixed $z$ and unrestricted rank the tests for $V_z(A)\le1$ reduce to linear inequalities at vertices of finitely many polytopes. Formula (4) retains quantification over $z$.

## 8. Scope

This argument is specific to a finite class of scalar observations and finitely many prescribed means. In particular, no result about arbitrary closed subspaces of $C(M)$ follows. For background on rank-one numerical indices see [Chica, Martín and Merí](https://www.ugr.es/~mmartins/Curriculum/Papers/pre-ChicaMartinMeri.pdf). The direct criterion in [NumericalBudget](NumericalBudget.md) computes the ordinary and rank-one indices explicitly on a nontrivial part of a path. The compression above applies also when that criterion is silent.


[NumericalSplitMean](../Lean/NumericalSplitMean.lean) and [NumericalCompression](../Lean/NumericalCompression.lean) prove the exact threshold equivalence (4) in the ordinary and rank-one cases, using **MeanGraph.index_finite** and **MeanGraph.rankOneIndex_finite**. Theorems **constant_output_iff** and **bounded_rank_iff** prove the reduction to operators with constant output and to rank at most $\dim Y$. Theorems **index_independent** and **rankOne_independent** give invariance under changes of the underlying compact probability space. The algebraicity conclusion uses quantifier elimination on paper.


The endpoint argument is formalized in [NumericalSplitClosed](../Lean/NumericalSplitClosed.lean), [NumericalCompact](../Lean/NumericalCompact.lean) and [NumericalAttainment](../Lean/NumericalAttainment.lean). **MeanGraph.index_attained** and **MeanGraph.rank_one_index_attained** produce norm-one operators with constant output attaining the ordinary and rank-one indices. The formal compactness proof uses a slightly different normalization. It fixes one observed value of the distinguished pair at modulus one, restricts the other tests first to strict inequalities at nonzero sampling differences, and then recovers the required non-strict bounds by shrinking these differences. The equality (3) for every finite operator uses the paper argument.

[NumericalRankCut](../Lean/NumericalRankCut.lean) proves equality of the ordinary, compact and finite-rank indices, including stabilization by rank $\dim Y$. [NumericalRankCriterion](../Lean/NumericalRankCriterion.lean) treats every positive rank cap $h$. Theorems **rankIndex_minimum**, **rankIndex_attained** and **rankIndex_independent** give the compact minimization with the distinguished-pair normalization, an attaining operator of rank at most $\min(h,\dim Y)$, and invariance under change of the measure space. [NumericalRankTests](../Lean/NumericalRankTests.lean) gives (4) with each rank cap via **rankIndex_finite**.
