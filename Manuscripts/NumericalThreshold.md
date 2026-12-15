# Simultaneous constraints and finite interpolation below one half

*Research draft, 15 December 2026. All spaces are real. Sections 1–4 present the three-observation argument. Sections 6–7 improve the endpoint and give a machine-checked realization on a fixed extreme boundary. Section 5 specifies the scope of the formalization.*

## 1. A dimension-free interval

For a real Banach space $X$ and an endomorphism $T$ write
$$
 v(T)=\sup\{|\phi(Tx)|:\|x\|=\|\phi\|=\phi(x)=1\},
 \qquad n(X)=\inf_{\|T\|=1}v(T).
$$
Assume $X\ne0$. Let $R:X\to Z$ be bounded and $q_i$ continuous scalar functionals indexed by an arbitrary set $I$. Write $qx=(q_i x)_i$. Consider three hypotheses.

1. $\|x\|=\max(\|Rx\|,\sup_i |q_i x|)$.
2. $q(B_X)$ is uniformly dense in the unit cube of $\ell_\infty(I)$.
3. For every bounded endomorphism $T$ of $X$, $\|RT\|\le v(T)$.

**Theorem 1.** The infimum of $n(X)$ over these systems lies in
$$
                   [9/20,\ 10/21].
$$
Three constraints suffice for the upper bound. A norm-one operator of rank two whose cube vanishes witnesses the upper estimate. In particular the minimum $1/2$ in the scalar atomless example of [the first note](NumericalIndex.md) does not extend to this class. Section 6 lowers the upper bound to
$$
           \alpha=\frac{700000}{1475007}=\left(\frac{59}{28}+\frac{1}{100000}\right)^{-1}
$$
using five observations. The five-observation integral model has index exactly $\alpha$.

The recursive [envelope estimate](NumericalEnvelope.md) strengthens the lower bound under the same three hypotheses. Combining the two improvements, the infimum over these systems lies in
$$
     \left[\frac{25000}{53021},\,\frac{700000}{1475007}\right].
$$
[NumericalGrid](../Lean/NumericalGrid.lean) proves the lower estimate, using a certificate of twenty rational quadratic inequalities. Section 2 retains the shorter argument giving $9/20$.

**Theorem 2.** There is a compact metrizable convex set $K$ such that every nonempty finite set of extreme points spans an exposed simplex face, these are all the nonempty finite-dimensional faces, and every affine effect on any of them extends to a continuous affine effect on $K$. Yet $9/20\le n(A(K))\le10/21$. Here $A(K)$ carries the supremum norm. The topology of the extreme boundary, the poset of finite-dimensional faces, their affine types and the extension property can all be kept fixed while the numerical index varies through $[10/21,1]$. The stronger result in Section 7 realizes every value in $[\alpha,1]$ with these properties and with affine retractions onto every nonempty finite-dimensional face.

## 2. The coordinate estimate

Fix $\|T\|=1$, write $t=v(T)$, and let $x\in B_X$. For any $i$, put $m=q_i x$ and $p=|q_iTx|$. We claim
$$
           (p-t)_+^2\ \le\ \tfrac12 t(1+t)(1-m^2).              \tag{1}
$$
Assume $q_iTx=p>t$, changing the sign of $x$ as needed. Delete the $i$-th constraint from the description of the unit ball, obtaining a convex body $C$ which may be unbounded. For $z\in C$ write $l=q_i z$. Then
$$
            (p-t)(l-1)\le t(1-m^2).                            \tag{2}
$$
This is immediate for $l\le1$. For $l>1$ put $w_\pm=(l-1)(\pm x)+(1\mp m)z$. Each lies in $(l\mp m)C$ and has $q_i w_\pm=l\mp m$. Consequently $|q_iTw_\pm|\le(l\mp m)t$. Multiply the upper inequality for $w_+$ by $1+m$ and the lower inequality for $w_-$ by $1-m$, then subtract. The $Tz$ terms cancel, giving $(l-1)p\le(l-m^2)t$.

Take $c=(1-t)/2$. Use the cube hypothesis to choose $g\in B_X$ with $q_i g$ within $\epsilon$ of 1 and all $q_jg$ within $\epsilon$ of $-q_jTx$ for $j\ne i$. Then
$$
 z=(Tx+cg)/(t+c+c\epsilon)\in C,\qquad
 l\ge (p+c-c\epsilon)/(t+c+c\epsilon).
$$
Indeed $1-c=t+c$ and $\|RT\|\le t$. Apply (2) and pass to the limit. This proves (1). See [NumericalEllipse](../Lean/NumericalEllipse.lean).

Suppose $t<9/20$. Choose $i,x$ as above with $p>999/1000$, possible by hypotheses 1 and 3. Inequality (1) with $t$ increased to $9/20$ gives $|m|\le3/10$. For every $j$, writing $m_j=q_j x$, $p_j=|q_jTx|$, it also gives
$$
                 p_j+\tfrac12 |m_j|\le 63/50.                 \tag{3}
$$
Indeed $(p_j-9/20)_+^2\le(261/800)(1-m_j^2)$, so the square of $(p_j-9/20)_++|m_j|/2$ is at most $261/400<(81/100)^2$.

This time take $g$ as above with error at most $1/1000$ and put
$$
             z=\tfrac{20}{13}(Tx+g/5).
$$
Then $\|Rz\|\le1$, $l\ge183/100$, and for $j\ne i$, by (3),
$$
       |q_j z|\le\tfrac{20}{13}\big(4p_j/5+1/5000\big)
                  \le 1+\tfrac35(1-|m_j|).
$$
We need only control the two endpoints $w_\pm$. The last estimate suffices because $(1\mp m)3/5\le l-1$. Hence $|q_j w_\pm|\le l\mp m$, and the same bound holds for the $R$-norm. The cancellation in (2) still applies. Thus
$$
       t\ge(1-1/l)p\ge (83/183)(999/1000)>9/20,
$$
a contradiction. These steps are checked in [NumericalTilt](../Lean/NumericalTilt.lean) and [NumericalImproved](../Lean/NumericalImproved.lean).

## 3. The three-constraint construction

Let $Y=\mathbb R\oplus_1\mathbb R\oplus_1\ell_\infty^3$, with $u=(a,b,w)$ and $w=(w_0,w_+,w_-)$. Put
$$
 r=10/21,\quad A=21/10,\quad B=7/4,\quad C=5/7,
 \qquad q_0=Ab+w_0,\quad q_\pm=\pm Ca+Bb+w_\pm.
$$
Define $Su=r(0,a,(0,-b,b))$. Then $S^3=0$, $\|S\|=r$ in $Y$, and $q_0(Su)=a$, $q_\pm(Su)=r(Ba\mp b)$. In particular all three outputs have modulus at most one on $B_Y$.

**Finite estimate.** For $\eta=1/5000$, if $\|u\|_Y\le1$, $|q_j u|\le1+\eta$ for all $j$ and $|q_i u|\ge1-\eta$, then $|q_i Su|\le r$. See [NumericalRobust](../Lean/NumericalRobust.lean). Here are details independent of the code. With $x=|a|$, $y=|b|$, the available bounds include
$$
 x+y\le1,\quad (1+C)x+(1+B)y\le2+\eta,\quad x+(1+A)y\le2+\eta.
$$
They follow from $|w_i|\le1-x-y$ and $\max(|Ca+Bb|,|-Ca+Bb|)=Cx+By$.
For $i=0$, $x\le(A-1)y+\eta$, and substitution in the second bound gives $x<r$. For $i=\pm$, distinguish whether $\pm a$ and $b$ have the same sign. With equal signs $(1-C)x\le(B-1)y+\eta$ and $|Ba\mp b|=|Bx-y|\le1$ using $x+y\le1$. With opposite signs either $(1+C)x\le(B-1)y+\eta$ or $(1-C)x+(1+B)y\le\eta$. In the first case use $x+(1+A)y\le2+\eta$ to get $Bx+y<1$, and the second case gives this directly.

Take $X=c(Y)$ with norm
$$
 \|f\|=\max\{\sup_n\|f_n\|_Y,\ \max_i |q_i(\lim f)|\}.
$$
The cube can be realized by constants $(0,0,w)$. The functionals $\sigma a+\tau b+w_i$, with $\sigma,\tau\in\{-1,1\}$, norm $Y$. For each such functional the convex hull of the two faces on which its modulus is one contains $B_Y$. This follows on the scalar summands and on the cube by varying the specified coordinate. Use the one-sum norm to combine the summands. At a fixed finite sequence position, replace its value by this convex combination. Neither the limit nor the other entries change. Testing the resulting saturated vectors proves $\|RT\|\le v(T)$, where $R$ retains the sequence with its ordinary supremum norm. See [NumericalDiamond](../Lean/NumericalDiamond.lean) and [NumericalSequence](../Lean/NumericalSequence.lean).

Let $Tf$ be the constant sequence $S(\lim f)$. Its norm is at most one and the constant $(1,0,0)$ gives equality. For $\|f\|=1$ the base norm of $Tf$ is at most $r$. Each active coordinate of $f$ has modulus at most $r$ on $Tf$ by the finite estimate. For all sufficiently small positive $s$ the inactive coordinates of $f\pm sTf$ remain below one, since there are only finitely many. Thus $\|f\pm sTf\|\le1+sr$. A norming functional gives $v(T)\le r$. This concludes Theorem 1. See [NumericalActive](../Lean/NumericalActive.lean), the [transfer theorem](../Lean/NumericalCounterexample.lean) and [NumericalThree](../Lean/NumericalThree.lean).


## 4. Enforcing exact finite interpolation by average constraints

We give a separate construction proving Theorem 2. The three-dimensional cube above provides the independent isolated coordinates. To avoid any pointwise linear relations among the other evaluations, impose the five-dimensional block conditions only on integrals.

Let $J$ index the twelve functionals $\sigma a+\tau b+w_i$ from Section 3. They give a linear isometry $D:Y\to\ell_\infty(J)$ with $D(0,0,\mathbf1)=\mathbf1$. Let $M$ be two disjoint copies $L,H$ of the unit interval, each equipped with its own uniform probability. Inside $C(M\times J)$ take the closed subspace $Z$ on which both vector means lie in $D(Y)$. Denote their inverse images by $u_L,u_H\in Y$. Each has norm at most the supremum norm of the function. Write $w_i(u)$ for the indicated cube coordinate.

Put $\delta=1/10000$. For $0\le s\le1$ define
$$
 \lambda_i^s(f)=w_i(u_L)+s\big(q_i(u_L)-w_i(u_L)\big)
                    +\delta\big(w_i(u_L)-w_i(u_H)\big).
$$
Adjoin three isolated points indexed by $i$ and prescribe the values there to be $\lambda_i^s(f)$. Let $X_s$ be this graph with its supremum norm on the enlarged compact space $\Omega=(M\times J)\sqcup\{0,+,-\}$. It contains constants. For prescribed isolated values $v\in[-1,1]^3$ take the functions on $L,H$ constant in the interval variable with values $D(0,0,\pm v/(1+2\delta))$, respectively. This leaves a strict margin on the whole nonisolated part, for every $s$.

**Interpolation with fixed averages.** On any single interval copy suppose the starting function is a constant $c\in(-1,1)$. To impose finitely many prescribed values $b_j\in[-1,1]$ choose disjoint continuous bumps $h_j$ with values in $[0,1]$, equal to one only at the prescribed points, with total integral as small as desired. Use
$$
 g=\sum_j b_j h_j + d(1-\sum_j h_j),\qquad
 d=\frac{c-\sum_j b_j\int h_j}{1-\sum_j\int h_j}.
$$
Then $|d|<1$ for small enough integrals. This preserves the mean, and $|g|<1$ everywhere else. Apply separately on each of the $2|J|$ copies, prescribing zero on any unused isolated points. Thus any finite set of point values in $[-1,1]$ can be realized in the unit ball with strict inequality outside it.

**Base estimate.** To test at a nonisolated point $p$, take $f$ of graph norm strictly below one and put $m=f(p)$. On its interval choose a bump $\alpha$ between zero and one and equal to one at $p$, with arbitrarily small support. Write $e=1-\|f\|>0$ and replace $\alpha$ by
$$
 b_0(t)=\alpha(t)e/(e+|f(t)-m|).
$$
Then $b_0|f-m|\le(1-b_0)e$. The functions $f+(1-m)b_0$ and $f-(1+m)b_0$ are bounded by one in modulus. For instance the first is $(1-b_0)f+b_0+b_0(f-m)$, and the other sign is identical. Subtract from $b_0$ a nonnegative multiple of a fixed nonzero continuous bump supported on a disjoint subinterval so its integral becomes zero. This multiple tends to zero with the support of $\alpha$, preserving the two bounds there. Extend the corrected bump $b$ by zero on the other interval copies. All means and all isolated coordinates stay unchanged. The two new functions attain $1,-1$ at $p$ and have $f$ as the convex combination with weights $(1+m)/2,(1-m)/2$. Testing with signed evaluation and taking limits proves the base estimate on the entire graph ball.

**Operator bound.** For $s=1$ map $f$ to the function with common constant vector $D(Su_L)$ on both intervals, completing it by the graph rule. Its isolated values are exactly $q_i(Su_L)$. As in Section 3 the norm is one, with witness $D(1,0,0)$ on both intervals. On the graph ball,
$$
       |\lambda_i^1(f)-q_i(u_L)|\le2\delta=1/5000.
$$
The robust estimate and the active-coordinate argument imply $v(T)\le10/21$. The base estimate and the cube property give $n(X_1)\ge9/20$. At $s=0$ the isolated functionals have norms at most $1+2\delta$ with respect to the base norm. Therefore $\|T\|\le(1+2\delta)v(T)$ on $X_0$.

**Affine realization.** Here is the argument used in the formalization. For any closed real unital subspace $X\subset C(\Omega)$ with strict finite interpolation, write $\delta_\omega$ for evaluation and let $K$ be their weak-star closed convex hull in $X^*$. This equals the state space $\{p:\|p\|\le1,\ p(1)=1\}$. Indeed for each such $p$ and $u\in X$,
$$
 p(u)+\|u\|\le\|u+\|u\|\mathbf1\|=\max_\Omega u+\|u\|.
$$
Separation proves the inclusion in $K$, and the reverse inclusion follows by convexity and closedness. Compactness follows by Banach–Alaoglu, and metrizability from separability of $X$.

Evaluation embeds $X$ isometrically in $A(K)$. To prove surjectivity, fix $f\in A(K)$ and $\varepsilon>0$. Its graph and the translate of the graph by $(0,\varepsilon)$ are disjoint compact convex sets in the product of $X^*$ with the weak-star topology and $\mathbb R$. Separation yields $u\in X$ and $c,d\in\mathbb R$ such that
$$
     p(u)+cf(p)<d<p(u)+c(f(p)+\varepsilon)\qquad(p\in K).
$$
In particular $c>0$, and $(d\mathbf1-u)/c$ approximates $f$ uniformly within $\varepsilon$. Completeness gives the assertion.

Every extreme state is an evaluation by Milman's converse. For a direct argument, a point outside the compact set of evaluations is excluded by each member of a suitable finite cover of that set by relatively open half-spaces whose closures still exclude the point. Intersect the closed half-spaces with $K$. Their union has compact convex hull, since it is a finite union of compact convex sets before taking the hull. This hull must equal $K$, so its extreme points lie in the union. Conversely strict interpolation at a singleton exposes the evaluation there. Interpolation of coordinate vectors proves linear independence of the evaluations, hence also injectivity. Compactness gives a homeomorphism of $\Omega$ onto the extreme boundary.

Prescribe one on a finite nonempty subset of $\Omega$ and strict inequality elsewhere. All extreme points of the maximizing face lie among these evaluations, so Krein–Milman identifies the face with their simplex. For any nonempty face $F$ one has $F=K\cap\operatorname{span}F$. Indeed every $p$ in the intersection can be written as $ax-by$ with $x,y\in F$, $a,b>0$. Evaluating at the order unit gives $a-b=1$. The equality $x=(p+by)/a$ now implies $p\in F$. In finite affine dimension the span is finite-dimensional and closed, hence $F$ is compact. Its extreme points belong to the independent evaluation family, so there are finitely many. Krein–Milman gives the claimed classification without assuming closedness. Rescaling the values of an affine effect at these vertices to $[-1,1]$, interpolating, and rescaling back gives its extension.

**Filling the interval.** The norm on the fixed vector space $Z$ varies continuously in $s$ in uniform multiplicative distance, since the differences of the isolated functionals are bounded by a constant times $|s-s'|$ on its unit ball. For completeness here is a quantitative proof of continuity. Let $\|T\|=1$, $\|x\|=1$, $h>0$, $y=x+hTx$ and take a norming functional $\phi$ at $y$. Then
$$
 \|y\|=\phi(x)+h\phi(Ty)-h^2\phi(T^2x)
      \le 1+h\,v(T)\|y\|+h^2.
$$
Using $\|y\|\le 1+h$ and $v(T)\le 1$ gives
$$
  1+h\,v(T)\le \max_\pm\|I\pm hT\|\le 1+h\,v(T)+2h^2.
$$
For the lower bound use each norming pair at the input and choose the sign. If equivalent norms distort operator norms by factors between $1/A$ and $A$ with $A\ge1$, the lower bound in the second norm and the upper bound in the first show that
$$
   |n(X')-n(X)|\le A(A-1)/h+(A^2-1)+2A^2h.
$$
Indeed the same operator in the second norm has norm at least $1/A$. Normalize it there, take the infimum in the first norm and interchange the norms. Letting $A\to1$ and then $h\downarrow0$ proves continuity.

Consequently these spaces realize every numerical index from $10/21$ to $1/(1+2\delta)$. For the remaining values below 1 use the scalar construction of [Section 3 of the first note](NumericalIndex.md) on $M\times J$ together with two of the isolated points, leaving the third as the scalar graph coordinate. The representing signed measure has no atoms and is supported on two interval copies. Its mass is one and its variation ranges over $(1,2]$. Ordinary continuous functions on $\Omega$ give index one. This proves Theorem 2 with the same boundary and finite-dimensional face data throughout.

## 5. Scope

The lower bound concerns systems satisfying all three hypotheses of Theorem 1. We have no universal positive lower bound under finite interpolation alone. The three-observation sequence construction in Section 3 and the integral construction in Section 4 are different spaces. Lean checks the sequence example, including completeness. For the integral model [NumericalMean](../Lean/NumericalMean.lean) and [NumericalMeanGraph](../Lean/NumericalMeanGraph.lean) prove the underlying interpolation and operator estimates. The specialization with a complete path of state spaces uses five observations. The separate three-observation integral model and the optional switch to scalar graphs at the end of Section 4 are paper arguments.

The machine-checked state-space argument applies to closed real unital function systems with the indicated interpolation property. [NumericalMilman](../Lean/NumericalMilman.lean) and [NumericalStates](../Lean/NumericalStates.lean) identify the states and the extreme boundary. [NumericalStateFaces](../Lean/NumericalStateFaces.lean) classifies finite-dimensional faces and extends their effects. [NumericalKadison](../Lean/NumericalKadison.lean) identifies the entire space of continuous affine functions by separating graphs, and [NumericalContinuity](../Lean/NumericalContinuity.lean) verifies the quantitative continuity estimate. The proof uses no assertion about arbitrary infinite-dimensional faces.

The relation of numerical index to rich subspaces of continuous functions, lushness and duality has been studied by [Boyko, Kadets, Martín and Werner](https://page.mi.fu-berlin.de/werner/preprints/miguelvovakostya.pdf) and [Kadets, Martín, Merí and Shepelska](https://www.ugr.es/~mmartins/Curriculum/Papers/2009-KadetsMartinMeriShepelska.pdf). Our comparison concerns exact finite interpolation including isolated points and a uniform bound under the specified simultaneous constraints. No priority claim is made for the perturbation or continuity principles. The novelty of the quantitative statements remains under review.


## 6. Five constraints

The [five-coordinate version](../Lean/NumericalFive.lean) sharpens the upper endpoint to $28/59$. Take the same construction with $\ell_\infty^5$, $r=28/59$, $A=59/28$ and two pairs of rows with $(B,C)=(58/33,29/40),(15/11,14/15)$. The second scalar coordinate maps to the cube in direction $\xi=(0,-1,1,-1,1)$, multiplied by $r$. The verified tolerance is $\eta=1/50000$. The numerical radius of the displayed sequence operator equals $r$ since taking the constant input $(1,0,0)$ also forces this lower bound by the base estimate. In fact the sequence space has index exactly $r$. For every operator $T$ its base output norm is bounded by $v(T)$ and all row norms on $Y$ are at most $A$, giving $\|T\|\le A v(T)$.

In Section 4 one can therefore use $|J|=20$, five isolated points and $\delta=1/100000$. All five functionals have value one on the order unit. The constant vector construction still realizes the enlarged cube, and on output constant functions all perturbations again cancel. [NumericalMeanFive](../Lean/NumericalMeanFive.lean) verifies completeness, constants, interpolation and the index bounds for the resulting integral model.

**Exact index of the integral model at $s=1$.** Every row on $Y\oplus_\infty Y$ has norm at most $A+\delta$. Indeed on the first copy its norm is the largest of the two absolute scalar coefficients and $1+\delta$, and on the second it has norm $\delta$. Again the base estimate gives $n(X_1)\ge\alpha$. To attain this lower bound, let $(a,b,w)$ be the first mean vector, and let $e_0$ denote the first cube unit vector. Use the following two output vectors, constant in the interval variable,
$$
       (0,\alpha a,\alpha b\xi),\qquad
       (0,0,\alpha b\xi-\alpha a e_0).
$$
Their maximum norm is at most $\alpha$ on the graph ball. The new isolated output at $0$ is exactly $a$, while the others equal the former outputs multiplied by $\alpha A<1$. Thus the operator has norm one, as seen by taking both inputs equal to $(1,0,0)$. Its cube vanishes.

At active nonzero rows the robust bound gives $\alpha A r=\alpha$. If the zeroth row is active, the tolerance bounds for the unperturbed rows give, with $x=|a|$, $y=|b|$,
$$
 x\le (A-1)y+\eta,\qquad (1+C_1)x+(1+B_1)y\le 2+\eta.
$$
Eliminating $y$ yields
$$
 x\le \frac{(A-1)(2+\eta)+(1+B_1)\eta}{(A-1)(1+C_1)+(1+B_1)}
       <\alpha.
$$
The active-coordinate argument now gives numerical radius at most $\alpha$. These two exact index computations are verified in [NumericalExactFive](../Lean/NumericalExactFive.lean). The perturbation of the second output vector accounts for the difference between the indices of the integral and sequence models.


## 7. A direct path to the entire interval

In the five-coordinate model replace the fixed $\delta$ in the graph equation by $s\delta$, retaining the factor $s$ on the original perturbation. At $s=0$ the extra constraints are redundant and the base estimate gives numerical index one. At every positive $s$ the strict margin on the intervals survives. At $s=1$ the new and old equations coincide, so Section 6 gives the exact index $\alpha$. By continuity the path realizes $[\alpha,1)$ at positive parameters. Use the whole $C(\Omega)$ for the endpoint one. The argument uses the continuous path of [NumericalMeanPath](../Lean/NumericalMeanPath.lean) and the common boundary of [NumericalBoundary](../Lean/NumericalBoundary.lean).

**Realization theorem.** Let $\Omega$ be the disjoint union of forty closed unit intervals and five isolated points. For every $r\in[\alpha,1]$ there is a compact metrizable convex set $K_r$ with $n(A(K_r))=r$. Its extreme boundary is homeomorphic to $\Omega$ and affinely independent. The map sending a finite subset of $\Omega$ to the convex hull of its evaluations is an order isomorphism onto the finite-dimensional faces, including the empty face. Every nonempty such face is an exposed simplex and a continuous affine retract. In particular every affine effect on it extends to a continuous affine effect on $K_r$.

Apply the state-space construction of Section 4 to these closed unital subspaces. The identification of $A(K_r)$ and the finite-face classification are formalized in [NumericalRealization](../Lean/NumericalRealization.lean). The construction is existential in the parameter realizing the requested index. The lower endpoint is exact for the example at $s=1$. Whether smaller values occur in the general class remains open here.

**Simultaneous positive interpolation.** Here is a direct proof of the stronger retraction assertion. Fix a nonempty finite set $S\subset\Omega$ and a map $\rho:\Omega\to S$ fixing $S$ pointwise. No continuity of $\rho$ is needed. For each $a\in S$, let $v_{a,i}$ be one if $\rho(i)=a$ and zero otherwise, where $i$ runs through the isolated points. Write $d=s\delta>0$ and put $b=1/|S|$. Prescribe the following means for the function indexed by $a$ on all sign copies belonging to $i$,
$$
             \beta_{H,a,i}=b,\qquad
             \beta_{L,a,i}=\frac{v_{a,i}+db}{1+d}.
$$
All these numbers are strictly positive and sum to one over $a$ on each interval. They lie in the required block subspaces with zero scalar coordinates, and the graph equation gives the isolated values $v_{a,i}$.

On a single interval write these means as $\beta_a$. Choose continuous functions $u_a$ with $0\le u_a\le1$ taking the Kronecker values at the prescribed points and with integrals less than $\beta_a$. This is possible since finite sets have measure zero. Put $w_a=u_a/\max(1,\sum_c u_c)$ and $W=\sum_c w_c$. Then $W\le1$ everywhere and $W=1$ on the prescribed set. Replace $w_a$ by
$$
         w_a+\frac{\beta_a-\int w_a}{1-\int W}(1-W).
$$
These functions are nonnegative, sum to one, have the exact means and retain the prescribed values. Together with the isolated values they give a partition of unity $(f_a)_{a\in S}$ in the graph. For a state $p$ the formula $\sum_{a\in S}p(f_a)\delta_a$ defines a continuous affine retraction onto the desired simplex. For the full space at the endpoint one, use the partition from any positive graph parameter. For the fixed-perturbation path of Section 6 use $d=\delta$ for all $s$.

[NumericalPartitions](../Lean/NumericalPartitions.lean) proves the partition argument for compact Hausdorff spaces with an outer regular probability measure having null singletons. [NumericalFiniteRetracts](../Lean/NumericalFiniteRetracts.lean) applies it to both paths. The complete theorem is `Winter.Numerical.Five.exact_realization_with_retractions` in [NumericalSharpProfile](../Lean/NumericalSharpProfile.lean).

**Keeping infinite-dimensional extension costs fixed.** Retain the perturbation $\delta$ at every parameter, including zero. The initial index is now $50000/50001$ by [NumericalEndpoint](../Lean/NumericalEndpoint.lean), and the final index is again $\alpha$. The same intermediate value argument realizes every $r\in[\alpha,50000/50001]$. Throughout this interval the common profile in [ThresholdFaces](ThresholdFaces.md) holds. For the closed convex hull $F_p$ of the evaluations on the initial intervals of length $0<p<1$ and all isolated points, both individual and linear extension from $A(F_p)$ to $A(K_r)$ are possible with bound $k$ exactly when
$$
            1\le k,\qquad 50000/50001+p<(1-p)k .
$$
These strictly nested exposed faces are infinite-dimensional Bauer simplices. [NumericalProfile](../Lean/NumericalProfile.lean) proves the norm criterion on the full affine spaces. [NumericalBauer](../Lean/NumericalBauer.lean) and [NumericalBauerProfile](../Lean/NumericalBauerProfile.lean) provide affine homeomorphisms from the respective spaces of probability measures, and verify strict nesting and unbounded extension costs. The combined result is `Winter.Numerical.Five.Threshold.exact_realized_profile` in [NumericalSharpProfile](../Lean/NumericalSharpProfile.lean).

