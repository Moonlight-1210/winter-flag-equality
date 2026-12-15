# Exact extension and retraction thresholds for exposed simplex faces

*Research draft, 15 December 2026. The thresholds for the concrete forty-interval graph are also formalized, as specified in Section 7. The proof uses the mean construction in [NumericalThreshold.md](NumericalThreshold.md) and the numerical example in [NumericalFive.md](NumericalFive.md).*

## 1. Statement

For a compact convex set $K$ let $A(K)$ be the continuous real affine functions with their supremum norm. Given a closed face $F$, let $R_F:A(K)\to A(F)$ be restriction. Define
\[
 \lambda(F,K)=\sup_{\|g\|\le1}\inf_{R_F f=g}\|f\|,\qquad
 \lambda_{\rm lin}(F,K)=\inf_{R_F S=I}\|S\|,
\]
where $S$ is a bounded linear operator. These definitions allow a finite infimum that is not attained. A continuous affine retraction $K\to F$ is equivalent to a positive unital linear right inverse. One implication uses composition. For the other, evaluate the right inverse at each point of $K$ and identify states of $A(F)$ with points of $F$.

**Theorem.** For any integer $k\ge2$ and $0<\delta\le1/100000$ put
\[
          m=2^k,\qquad
          \kappa=(1+2\delta)^{-1},\qquad
          \theta=\frac{1-\kappa}{2}=\frac{\delta}{1+2\delta}.
\]
There is a family $(K_s)_{0\le s\le1}$ of compact metrizable convex sets with a common extreme boundary $\Omega$ consisting of $10m$ interval copies and five isolated points, with the following properties.

* Every nonempty finite set of extreme points spans an exposed simplex face. These are all the nonempty finite-dimensional faces. Every one of them is a continuous affine retract.
* For $0\le p<1$ let $E_p$ consist of the initial closed interval $[0,p]$ in each copy and all the isolated points. The closed convex hull $F_{s,p}$ of $E_p$ is an exposed Bauer simplex, affinely homeomorphic to the probability measures on $E_p$. For all $s$,
\[
 \boxed{\quad
 \lambda(F_{s,p},K_s)=\lambda_{\rm lin}(F_{s,p},K_s)
       =\max\left\{1,\frac{\kappa+p}{1-p}\right\}.
 \quad}                                                        \tag{1}
\]
  A contractive linear right inverse exists exactly for $p<\theta$. For every $p\ge\theta$ one sign-valued boundary datum has no extension attaining its infimum in (1).
* For $p<\theta/m$, the face $F_{s,p}$ is an affine retract for every $s$. At $s=0$ this is the exact threshold, including failure at equality.
* The numerical index of $A(K_0)$ is $\kappa$, and that of $A(K_1)$ is $(59/28+\delta)^{-1}$. All indices in $[(59/28+\delta)^{-1},\kappa]$ occur as $s$ varies.

Thus the whole profile (1), including attainability, can stay fixed as the numerical index varies. In each example the extension costs on infinite-dimensional exposed simplex faces are unbounded. Also the ratio of the threshold for contractive linear extension to the threshold for affine retraction can be arbitrarily large.

## 2. The function system

Let $I=\{0,(1,+),(1,-),(2,+),(2,-)\}$ and $\Gamma=\{-1,1\}^k$. Put
\[
 Y=\ell_1^k\oplus_1\ell_\infty^I,\qquad
 D(a,w)_{\gamma i}=\gamma\cdot a+w_i.
\]
Here $\gamma\in\Gamma$, $i\in I$. The map $D$ is an isometry, since at any fixed $i$ both signs of the full $\ell_1$-norm are possible in the first term. Write the interval copies as $(U,\gamma,i)$, with $U=L,H$. Require the two vectors of uniform means of the interval functions to belong to $D(Y)$. Denote their preimages by $(a_U,w_U)$. Use the constants $A,B_j,C_j$ of [NumericalFive.md](NumericalFive.md), and linear forms on $\mathbb R^k$
\[
       l_0(a)=A a_2,\qquad l_{j,\sigma}(a)=\sigma C_j a_1+B_j a_2.
\]
The function space $X_s\subset C(\Omega)$ consists of these functions with isolated values
\[
         f(i)=(1+\delta)w_{L,i}-\delta w_{H,i}+s\,l_i(a_L).         \tag{2}
\]
It is closed and contains constants. Let $K_s$ be its state space, with the weak-star topology. It is compact metrizable. The canonical map $X_s\to A(K_s)$ is onto and isometric by the argument in [NumericalThreshold.md, Section 4](NumericalThreshold.md). In particular the norm on $A(K_s)$ is exactly the supremum over $\Omega$. We identify boundary points with their evaluations.

The following proofs also apply to the three-observation version in that note, using its own coefficients and $\delta$. The numerical constants and the rank-one comparison in Section 6 below concern the five-observation version.

## 3. The exposed faces

Take a nonempty compact $E\subset\Omega$ containing all isolated points, and suppose its intersection with each interval has Lebesgue measure less than one. Write $E_j$ for that intersection, with $j=(U,\gamma,i)$ indexing the copy. Choose $0<\tau$ very small. Prescribe the means
\[
       c_L=1-\tau,\qquad c_H=1-(1+\delta)\tau/\delta
\]
on all corresponding copies. They give $a_L=a_H=0$ and all isolated values one. Each interval function can be chosen equal to one precisely on its $E_j$, strictly below one elsewhere, and with the prescribed mean. For instance subtract a suitable positive multiple of the distance to $E_j$ from one, using a constant when $E_j$ is empty. This exposes exactly the closed convex hull $F_s(E)$ of the evaluations in $E$. Indeed each state is represented by a probability on $\Omega$ by Hahn–Banach and positivity, and its mean of the exposing function is one precisely when that probability is supported on $E$.

To see that the face is a simplex, first observe that $X_s\to C(E)$ is onto. Given isolated values $v=(v_i)$, choose means
\[
           a_L=a_H=0,\qquad w_L=\kappa v,\qquad w_H=-\kappa v.   \tag{3}
\]
These satisfy (2). Extend the given data continuously on each interval, then add a multiple of a nonzero nonnegative continuous bump in the complement of $E_j$ to adjust its integral. This changes none of the prescribed values.

Sending a probability on $E$ to its barycenter in $F_s(E)$ is now injective by surjectivity onto $C(E)$, and onto by exposure. It is a continuous affine bijection from a compact space to a Hausdorff space. Its inverse is therefore continuous, and the extreme points are precisely the Dirac masses. This proves the Bauer simplex assertion. Continuous affine functions on the simplex are exactly integrals of continuous functions on $E$, by density of finitely supported probabilities. Their norms agree with the boundary supremum by testing the Dirac masses. Consequently $R_{F_s(E)}$ is isometrically identified with restriction to $C(E)$.

For finite sets, also allowing omitted isolated points, the interpolation argument of [NumericalThreshold.md](NumericalThreshold.md) applies without change to any number of sign coordinates. More generally, Section 5 below proves positive unital extension for all sufficiently small compact subsets and we explain exposure there.

## 4. Exact extension norm

We first give a bounded linear extension procedure on $E_p$. On each interval let $g$ be the supplied function on $[0,p]$. Extend it constantly past $p$ and call the result $\widetilde g$. Choose a common continuous function $b$ equal to one on $[0,p]$, strictly below one elsewhere and decreasing to zero in a short interval to the right. Let $z=\int b$, arbitrarily close to $p$ from above. For the target mean $c$ in (3) use
\[
          b\widetilde g+(1-b)d,\qquad
          d=\frac{c-\int b\widetilde g}{1-z}.
\]
The procedure is linear in all the data, preserves the prescribed values and has norm at most
\[
                  \max\{1,(\kappa+z)/(1-z)\}.
\]
Indeed every $|c|\le\kappa$ for unit data. This gives the required upper bound in (1) and a contraction if $p<\theta$ by choosing $z<\theta$. In that case the functions are strictly below one in modulus off $E_p$.

For the lower bound take nonzero weights $h=(h_i)$ with $\sum_i h_i l_i=0$. One explicit choice in the given order is
\[
              h=(0,B_2,B_2,-B_1,-B_1).
\]
For three observations one can use $(-2B/A,1,1)$. Let $\xi_i=\operatorname{sign}(h_i)$, using either sign when $h_i=0$. Prescribe $\xi_i$ at the isolated points, $-\xi_i$ on every initial interval in group $(L,i)$ and $\xi_i$ on every initial interval in group $(H,i)$. These continuous data have norm one. If $f$ extends them with norm $M$, then
\[
     \xi_i w_{L,i}\le (1-p)M-p,\qquad
    -\xi_i w_{H,i}\le (1-p)M-p .
\]
In fact $w_{U,i}$ averages the means over the $m$ sign copies, as all signs sum to zero. Multiplying (2) by $h_i$ and summing gives
\[
   \sum_i |h_i|\le (1+2\delta)\big((1-p)M-p\big)\sum_i |h_i|.
\]
Hence $M\ge(\kappa+p)/(1-p)$. Together with $M\ge1$ this proves (1). At $p\ge\theta$, attainment of the claimed value would require equality in every interval bound with $h_i\ne0$. On the open complement of $[0,p]$ each such function would have to equal the constant of magnitude $M$ and sign opposite to its value at $p$. This contradicts continuity. Neither the prescribed datum nor a linear extension operator can attain the infimum there.

The same linear upper bound with $p$ replaced by the largest measure of an interval intersection holds for arbitrary compact $E$ containing the isolated points. One can extend interval data linearly and positively by linear interpolation across each complementary gap, with constants on outer gaps. Use zero for empty data. Choose the cutoff equal to one exactly on $E_j$ with integral arbitrarily close to its measure.

## 5. Affine retractions

Let $E$ be compact as in Section 3, with every interval intersection of measure less than $\theta/m$. Choose the preceding positive interpolation and a cutoff $b_j$ on each interval copy, with $\int b_j<\theta/m$. The integral of $b_j\widetilde g_j$ defines a positive functional $\mu_j$ on $C(E)$ of norm less than $\theta/m$. Use the zero functional and zero cutoff for an empty intersection.

For each $i$, choose a probability measure $\rho_i$ on $E$ dominating the positive measure
\[
      \frac{1+\delta}{\delta}\sum_{\gamma\in\Gamma}\mu_{L,\gamma,i}
                    +\sum_{\gamma\in\Gamma}\mu_{H,\gamma,i}.
\]
Indeed the displayed mass is strictly below
$m(\theta/m)((1+\delta)/\delta+1)=1$.
Prescribe the following mean functionals in all the sign copies of the corresponding group:
\[
       \nu_{H,i}=\rho_i,\qquad
       \nu_{L,i}=\frac{\delta_i+\delta\rho_i}{1+\delta},
\]
where $\delta_i$ denotes point evaluation. These satisfy (2) with zero scalar components for all input data, and $\nu_{U,i}\ge\mu_{U,\gamma,i}$. Fill in the remaining means by using the interval formula of Section 4 with
\[
                 d_j(g)=
             \frac{\nu_{U,i}(g)-\mu_j(g)}{1-\int b_j}.
\]
The resulting linear extension is positive and preserves the constant one. For empty data on an interval the entire output there is $d_j(g)$. This construction proves existence of a continuous affine retraction.

For a nonempty $E$ omitting some isolated points, first add them. The resulting space of probabilities retracts onto the probabilities on $E$ by sending each omitted point to one fixed point of $E$. The smaller set itself also spans an exposed face of $K_s$. To see this, prescribe one on $E$ and zero at added isolated points. Use (3) and the cutoff construction of Section 4 with $\int b_j<\theta$; all remaining points have modulus strictly below one. The same reasoning and surjectivity show it is a Bauer simplex.

Consequently every nonempty finite set of evaluations spans an exposed simplex face and is an affine retract in the stated sense. All extreme states are evaluations, by splitting a representing probability on a nonconstant affine coordinate and using separability. Any finite-dimensional face equals the intersection of its affine hull with $K_s$ by relative interior, hence is compact. Its extreme points are extreme in $K_s$ and therefore form a finite set by independence of every finite collection of evaluations. This proves the assertion on all finite-dimensional faces.

### Sharpness of the retraction threshold at zero

Suppose $s=0$ and a positive unital extension exists on $E_p$. The mean on each interval copy is then a probability measure $\nu_{U,\gamma,i}$ on $E_p$ as a functional on the input data. The mean constraints imply
\[
 \nu_{U,\gamma,i}=W_{U,i}+\gamma\cdot A_U,\qquad
 (1+\delta)W_{L,i}-\delta W_{H,i}=\delta_i,                       \tag{4}
\]
where $W_{U,i}$ are probability measures obtained by averaging over the signs, and $A_U$ is a vector of signed measures. For each Borel set $B\subset E_p$, positivity for every sign gives
\[
               W_{U,i}(B)\ge\|A_U(B)\|_1.
\]
Because $|I|\ge2$ and this same $A_U$ occurs for every $i$, the measure $W_U=\sum_i W_{U,i}$ dominates each $\nu_{U,\gamma,i}$. Indeed the terms in the sum other than $i$ cover $\gamma\cdot A_U(B)$.

Let $B_{U,\gamma,i}$ be the initial interval of the indicated copy as a subset of $E_p$, and let $B_U$ be their union over $\gamma,i$. Each such interval is clopen in $E_p$. The extension of its indicator equals one throughout the initial interval and at its right endpoint. Positivity and continuity give a strictly positive additional integral to its right. Consequently
\[
 W_U(B_U)\ge\sum_{\gamma,i}\nu_{U,\gamma,i}(B_{U,\gamma,i})
                            >m|I|p.
\]
Equation (4) implies $W_H(B_L)=(1+\delta)W_L(B_L)/\delta$. The two sets $B_L,B_H$ are disjoint. Therefore
\[
       |I|=W_H(E_p)>
              \left(\frac{1+\delta}{\delta}+1\right)m|I|p.
\]
This forces $p<\theta/m$. It includes the exclusion of equality and proves sharpness.

## 6. Numerical indices

The arguments of [NumericalThreshold.md](NumericalThreshold.md) apply with the extra scalar coordinates unused in (2). On the enlarged space the $k$ coordinates are read through their integrals and the output uses only the first two. Dropping the unused coordinates is contractive, and the five-observation estimate applies to the remaining data with error at most $2\delta\le1/50000$. The base estimate uses a bump of integral zero on one interval copy and is unaffected by the number of other copies. The same cube and norm estimates give the lower bound $9/20$ and the upper bound $28/59$ at $s=1$. The sharper computation in [NumericalSeparation, Section 2](NumericalSeparation.md) gives the exact value $(59/28+\delta)^{-1}$. For smaller $\delta$ take the same corrected output with the corresponding value of the reciprocal. Its zeroth output stays equal to $a$, and the required active bound on $|a|$ only increases. In higher dimension the additional scalar coordinates enter only the input norm, so all estimates persist. This also gives a strict rank-one separation at $s=1$.

Here the index at $s=0$ can be computed exactly. For any operator $T$ on $X_0$, the base estimate controls the norm of every interval output by $v(T)$. Formula (2) controls each isolated output by $(1+2\delta)v(T)$, so $n(X_0)\ge\kappa$.

For the opposite inequality fix $i$. Write $f_{U,i}(t)$ for the average over its $m$ sign copies. Let $\sigma$ be one on the first half of the unit interval and minus one on the second. Set
\[
 u(f)=\kappa\left(
   (1+\delta)\int\sigma(t) f_{L,i}(t)\,dt
          -\delta\int\sigma(t) f_{H,i}(t)\,dt\right).
\]
On the unit ball one has $|u(f)|+\kappa|f(i)|\le1$ by taking the two signs and splitting the integrals into halves. Also $\|u\|=1$. Use continuous approximations to $\sigma$ of zero mean and modulus at most one on the $L,i$ copies and their negatives on the $H,i$ copies, with zero data elsewhere. For instance interpolate linearly across a shrinking symmetric interval at the jump. These functions have all means zero.

Choose $g$ equal to one at $i$, zero at the other isolated points, and constant on each interval copy with the means (3) for these isolated values. Then $\|g\|=1$ and its base norm is $\kappa$. The rank-one operator $Tf=u(f)g$ has norm one. Its base outputs are bounded by $\kappa$ and its only possibly nonzero active isolated output is bounded by $1-\kappa\le\kappa$. The finite active-coordinate argument gives $v(T)\le\kappa$. Hence $n(X_0)=\kappa$.

The graph norms on the fixed base space vary continuously in uniform multiplicative distance. By the numerical-index continuity argument in [NumericalThreshold.md, Section 4](NumericalThreshold.md) they realize the stated interval while the boundary, the nested simplex faces and all constants (1) are kept fixed.

## 7. Scope and related questions

The distinction between extending individual affine functions and finding a positive simultaneous extension belongs to the classical theory of compact convex sets. See [*Extensions of continuous affine functions*](https://msp.org/pjm/1970/35-1/pjm-v35-n1-p03-s.pdf) and [*On Banach space valued extensions from split faces*](https://msp.org/pjm/1972/42-1/pjm-v42-n1-p01-p.pdf). The formulas here quantify the two thresholds in one family. No priority or general characterization is claimed. For the five-observation model with $k=2$ and $\delta=1/100000$, [NumericalFaceThreshold](../Lean/NumericalFaceThreshold.lean) proves linear interpolation with a prescribed mean and the strict obstruction. [NumericalThresholdGraph](../Lean/NumericalThresholdGraph.lean) proves the corresponding theorem for a general graph subject to explicit linear and dual certificates. [NumericalThresholdFive](../Lean/NumericalThresholdFive.lean) supplies both certificates in the actual space of forty interval functions with five isolated coordinates. In the notation of this paper the theorem **Five.interpolates_iff** states, for $K\ge1$, that a linear right inverse of norm at most $K$ exists precisely when
\[
                  50000/50001+p < (1-p)K.
\]
The theorem **Five.strict_cost** excludes equality even with a separate extension chosen for one fixed datum. In [NumericalRetractFive](../Lean/NumericalRetractFive.lean), **Five.retracts_iff** proves that a unital contraction exists at $s=0$ precisely when $p<1/400008$. In particular **Five.separated_thresholds** verifies that $p=1/200004$ admits a contractive linear extension but no unital contractive linear extension. These statements use continuous functions on the initial intervals with the usual supremum norm. For this five-observation system [NumericalThresholdStates](../Lean/NumericalThresholdStates.lean) proves exposure and the exact continuous affine retraction threshold, including the separating example. [NumericalRealization](../Lean/NumericalRealization.lean) establishes the general state-space realization and the identification of finite-dimensional faces. The general family indexed by $k$ is treated on paper.

[NumericalEndpoint](../Lean/NumericalEndpoint.lean) proves **Five.rank_one_endpoint**, **Five.index_exact** and **Five.fixed_profile_continuum**. The formal argument simplifies the choice of $u$ in Section 6. One balanced observation on the single $(L,(+,+),0)$ copy suffices. Indeed saturation at isolated point zero forces $|w_{L,0}|\ge(1-\delta)/(1+\delta)$. The means on opposite copies sum to $2w_{L,0}$ and both have modulus at most one. Thus on the chosen copy the mean has modulus at least $99997/100001$. This gives the required active-coordinate bound. Consequently a norm-one rank-one operator achieves the numerical index at $s=0$. Continuity along this fixed-$\delta$ path and the bound at $s=1$ prove that all indices in $[28/59,50000/50001]$ occur with identical extension profiles.


The more general result in [NumericalBudget](NumericalBudget.md) gives a full initial interval on which the numerical and rank-one indices can be calculated explicitly. [NumericalCompression](NumericalCompression.md) reduces both indices on the entire path to finite-dimensional tests.


[NumericalProfile](../Lean/NumericalProfile.lean) proves the common profile on the full continuous affine function spaces via **Five.Threshold.realized_profile**, for every real cost bound. The theorem **Five.Threshold.separates_on_affine** gives the separation for an exposed face itself. [NumericalFiniteRetracts](../Lean/NumericalFiniteRetracts.lean) verifies that every nonempty finite-dimensional face in these examples admits a continuous affine retraction. The theorem **Five.Threshold.exact_realized_profile** in [NumericalSharpProfile](../Lean/NumericalSharpProfile.lean) gives the strengthened interval $[700000/1475007,50000/50001]$, including the probability-simplex representation, infinite dimension at positive lengths, strict nesting and unbounded extension costs in [NumericalBauerProfile](../Lean/NumericalBauerProfile.lean).


The endpoint improvement and the rank-two minimum for $k=2$, $\delta=10^{-5}$ are formalized in [NumericalExactFive](../Lean/NumericalExactFive.lean) and [NumericalRankTwo](../Lean/NumericalRankTwo.lean).
