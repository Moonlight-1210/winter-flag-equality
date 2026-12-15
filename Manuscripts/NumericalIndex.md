# Exact numerical indices under finite affine interpolation

*Research note, 15 December 2026. All spaces are real. This note strengthens the upper bound in Section 3 of [AffineExtension.md](AffineExtension.md). The proof is mathematical. The priority of the exact formula has not been established.*

## 1. A scalar constraint on a Banach ball

The following observation separates a general estimate from the function-space example. If \(Y\) is Banach, \(\lambda\in S_{Y^*}\) and \(0<d<1\), put
\[
   B=\{f\in B_Y:|\lambda f|\le d\},\qquad
   U=\{f\in B_Y:|\lambda f|=d\}.
\]
Then
\[
                 (1-d)B\subseteq\overline{\operatorname{conv}}\,U.       \tag{1}
\]
The coefficient is best possible uniformly in \(Y,\lambda\).

Indeed take \(f\in B\), \(m=\lambda f\). For \(|m|=d\) use symmetry of \(U\). Otherwise choose \(z\in B_Y\) with \(l=\lambda z>d\), and put
\[
       t=\frac{d-m}{l-m},\qquad s=\frac{d+m}{l+m}.
\]
The points \((1-t)f+tz\) and \((1-s)f-sz\) belong to \(U\). Their convex combination with weights \(s/(s+t),t/(s+t)\) equals
\[
        \frac{d(l-d)}{dl-m^2}\, f .
\]
This coefficient is at least \(1-d/l\). Use symmetry again, then let \(l\uparrow1\). In \(\ell_\infty^2\) take the arithmetic mean as \(\lambda\). Half the coordinate difference has norm one on \(B\) and supremum \(1-d\) on \(U\), proving optimality.

Let \(X\) be \(Y\) with norm \(\max(\|f\|_Y,|\lambda f|/d)\), and set \(\eta=\lambda/d\). The numerical radius is the supremum of \(|\phi(Tx)|\) over norm-one \(x,\phi\) with \(\phi(x)=1\). By testing \(\pm\eta\) on \(U\), (1) gives
\[
                     v_X(T)\ge(1-d)\|T^*\eta\|_{X^*}.                  \tag{2}
\]
The argument requires no norm attainment by \(\lambda\).

## 2. An exact formula for atomless hyperplanes

Let \(M\) be a compact Hausdorff space and \(\Lambda\) a finite regular signed measure whose variation is atomless and has mass \(A>1\). Let \(y\) be an additional isolated point. Define
\[
 X_\Lambda=\left\{f\in C(M\sqcup\{y\}):f(y)=\int_M f\,d\Lambda\right\}.
\]
This is the norm of Section 1 on \(C(M)\) for \(d=1/A,\ \lambda=\Lambda/A\). In formulas a function on \(M\) is identified with its graph in \(X_\Lambda\).

**Theorem.** The numerical index \(n(X_\Lambda)\) and the index obtained by restricting the infimum to rank-one operators coincide. Their common value is
\[
            \boxed{\ \max\{A^{-1},\,1-A^{-1}\}\ }.                    \tag{3}
\]
In particular the minimum within this family is \(1/2\), attained at \(A=2\).

**Lower bound.** For every \(p\in M\),
\[
                        \|T^*\delta_p\|\le v(T).                     \tag{4}
\]
To prove this fix \(f\in B_{X_\Lambda}\) and \(0<\varepsilon<1\), and set \(f_0=(1-\varepsilon)f|_M\). Regard \(T^*\delta_p\) as a functional on \(C(M)\) using the equivalent graph norm. Represent it by \(\xi=c\delta_p+\xi_0\) with \(|\xi_0|(\{p\})=0\). For arbitrarily small \(\delta>0\), choose a neighborhood \(O\) of \(p\) with \(2|\Lambda|(O)<\varepsilon\) and \(|\xi_0|(O)<\delta\). Choose \(0\le b\le1\) continuous, supported in \(O\), with \(b(p)=1\). Both
\[
                       f_\pm=(1-b)f_0\pm b
\]
belong to the graph ball since their \(\Lambda\)-integrals change by less than \(\varepsilon\). They have norm one, tested by \(\pm\delta_p\). Thus \(|\xi_0(f_0)\pm c|\le v(T)+2\delta\). Taking the larger absolute value gives \(|\xi(f_0)|\le v(T)+2\delta\). Let \(\delta,\varepsilon\) tend to zero. This proves (4), including points off the support of the measure.

It follows that \(\|Tf\|_{C(M)}\le v(T)\|f\|_X\) and hence \(\|T^*\delta_y\|\le A v(T)\). Estimate (2) gives \(v(T)\ge(1-1/A)\|T^*\delta_y\|\) as well. Taking the maximum over all output coordinates gives the required lower bound.

**Rank-one upper bound.** Write \(\rho=|\Lambda|/A\) and \(\Lambda=A\tau\rho\) with \(\tau=\pm1\) almost everywhere. Choose a measurable sign \(\sigma\) with zero \(\rho\)-mean by atomlessness. Put
\[
                 w(f)=\int_M \sigma\tau f\,d\rho .
\]
Then \(\|w\|_{X^*}=1\). Indeed continuous functions bounded by one approximate \(\sigma\tau\) in \(L^1(\rho)\) by regularity. Their \(\Lambda\)-integrals tend to zero, so eventually they are in the graph ball. For \(f\in B_X\) the two half-mass sets give
\[
                  |w(f)|+|\lambda f|\le1 .
\]
Choose \(g\) with \(g(y)=1\) and \(\|g|_M\|_\infty\le d+\varepsilon<1\), by the definition of the variation norm and rescaling. Then \(Tf=w(f)g\) has norm one. If \(|f(y)|=1\) the numerical test is at most \(1-d\). Otherwise a norm-preserving representing signed measure of a functional norming \(f\) is concentrated on \(\{|f|=1\}\), hence gives zero mass to \(y\). The test is at most \(d+\varepsilon\). Let \(\varepsilon\downarrow0\). This proves (3).

## 3. Finite-dimensional face data and a continuum of indices

Suppose now that \(M\) is compact metrizable and \(\Lambda(M)=1\). The space contains constants. Its state space \(K_\Lambda=\{\phi\in B_{X_\Lambda^*}:\phi(1)=1\}\) with the weak-star topology is compact, metrizable and convex. Evaluation identifies \(X_\Lambda\) isometrically with \(A(K_\Lambda)\). Indeed every state is represented by a probability on \(M\sqcup\{y\}\) by norm-preserving Hahn–Banach extension and positivity. If the closed image of \(X_\Lambda\) failed to equal \(A(K_\Lambda)\), separate by a signed measure on the state space. Its positive and negative parts have equal masses and equal barycenters, hence integrate every continuous affine function equally, a contradiction. The barycenter identity follows by weak approximation by finite probabilities.

Prescribe arbitrary real numbers in \([-1,1]\) at finitely many points of \(M\sqcup\{y\}\), prescribing zero at \(y\) when omitted. These are simultaneously attained by a graph-ball function with strict inequality at all remaining points. Start with \(q\in C(M)\), \(\|q\|_\infty\le1\), \(\Lambda(q)>1\). Use \(c q\) for \(-1\le c\le1\) and adjust the specified points of \(M\) by disjoint bumps, interpolating between \(cq\) and each prescribed value. The bumps can have arbitrarily small variation measure of their supports and equal one only at their centers. The resulting integrals at \(c=\pm1\) still strictly bracket \([-1,1]\). Solve for the prescribed \(y\)-value by continuity, obtaining \(|c|<1\).

Consequently the point evaluations are linearly independent on every finite subset. Every finite collection spans an exposed simplex face by prescribing one there. Extreme states are precisely point evaluations by the probability representation and extremality. A finite-dimensional face is compact since it equals the intersection of the state space with its affine hull (use a relative interior point). It has only finitely many extreme points by linear independence. Hence the finite-dimensional faces are exactly these simplices. Every effect on them extends without increasing the range, using rescaling when necessary.

For two disjoint compact intervals with uniform probabilities \(\mu,\nu\) put
\[
                  \Lambda=\frac{A+1}{2}\mu-\frac{A-1}{2}\nu.
\]
For \(1<A\le2\), (3) gives all indices in \([1/2,1)\). The example with coefficients \(4/3,-1/3\) has index **exactly \(3/5\)**. Taking \(3/2,-1/2\) yields \(1/2\). The value one is obtained on the ordinary probability simplex over the same compact space including the isolated point, since its affine function space is \(C(M\sqcup\{y\})\). For this last fact the bump argument (4) works at every point with no scalar constraint. Thus the finite-dimensional face poset, all its affine types and even the topology on the set of extreme points can be kept fixed throughout this interval. The theorem makes no universal lower-bound claim for compact convex sets satisfying the same finite interpolation property.

For related results on C-rich subspaces and numerical index one see [Boyko, Kadets, Martín and Werner](https://page.mi.fu-berlin.de/werner/preprints/miguelvovakostya.pdf). The isolated point is essential to the construction of the upper bound here. See also [Lushness, numerical index one and duality](https://www.sciencedirect.com/science/article/pii/S0022247X09002649) for related structure results. These references do not serve as a priority certificate for (1)–(3).


## 4. A uniform bound for simultaneous constraints

Here is a dimension-free extension in a different direction. It permits arbitrary dependence of the measures. Let \(X\) be a real Banach space, \(R:X\to Y\) a bounded operator and \(q:X\to\ell_\infty(I)\) a contraction. Suppose

1. \(\|x\|=\max\{\|Rx\|,\|qx\|_\infty\}\).
2. The closure of \(q(B_X)\) contains the cube \(B_{\ell_\infty(I)}\), in the uniform norm.
3. \(\|RT\|\le v_X(T)\) for every bounded \(T:X\to X\).

Then
\[
             \boxed{\, n(X)\ge (5-\sqrt{17})/2 = 0.438447\ldots \,}.       \tag{5}
\]
The bound is uniform even in the number of coordinates. Sharpness of this constant is open in this note.

**Proof.** Normalize \(\|T\|=1\) and write \(t=v_X(T)\). We may take \(t<1\). The first and third assumptions imply \(\sup_i\|q_iT\|=1\), where \(q_i\) is the scalar coordinate functional. Fix a pair \(i,x\) with \(x\in B_X\) and \(r=q_iTx\) arbitrarily close to one from below. Put \(c=(1-t)/2\), and use the second assumption to choose \(g\in B_X\) with \(qg\) within \(\varepsilon\) of the vector whose \(i\)-th coordinate is one and whose other coordinates are \(-q_jTx\). Set
\[
    z=\frac{Tx+cg}{t+c+c\varepsilon}.
\]
Deleting the \(i\)-th coordinate bound leaves \(z\) feasible. Indeed \(\|Rz\|\le1\), and for \(j\ne i\) the numerator in coordinate \(j\) has absolute value at most \(1-c+c\varepsilon=t+c+c\varepsilon\). Write \(l=q_i z\), so
\[
 l\ge\frac{r+c(1-\varepsilon)}{t+c+c\varepsilon}.
\]
For sufficiently good approximations \(l>1\).

The argument of Section 1 applies directly in the convex symmetric set given by the remaining inequalities, even if that set is unbounded. For \(f\in B_X\), put \(m=q_i f\). Intersect the segments from \(f\) to \(z,-z\) with the hyperplanes \(q_i=\pm1\). The intersections belong to \(B_X\), and the convex combination canceling the \(z\) coefficient gives \((l-1)f/(l-m^2)\). Thus \((1-1/l)f\) lies in the convex hull of points of \(B_X\) saturating the \(i\)-th bound. The endpoints \(|m|=1\) follow immediately by symmetry. Using \(\pm q_i\) as norming functionals gives \(t\ge(1-1/l)\|q_iT\|\ge(1-1/l)r\). Pass to \(r\to1\), \(\varepsilon\to0\) to get
\[
 t\ge 1-\frac{t+c}{1+c}=\frac{2(1-t)}{3-t}.
\]
This is \(t^2-5t+2\le0\), proving (5).

**Application.** Let \(\Lambda_1,\ldots,\Lambda_m\) be atomless regular signed measures on a compact Hausdorff space \(M\). Give \(C(M)\) the graph norm
\[
       \|f\|_X=\max\{\|f\|_\infty,\max_j|\Lambda_j f|\}.
\]
Assume \(\|\sum b_j\Lambda_j\|\ge\sum |b_j|\) for all real coefficients. This condition is exactly simultaneous approximation of the isolated-coordinate cube. By finite-dimensional separation the closure of the image of the original unit ball contains the cube. Scaling approximants by a factor tending to one puts them in the graph ball. Conversely the inequality follows by testing sign patterns. Assumption 3 follows from (4), choosing the same bump with \(2|\Lambda_j|(O)<\varepsilon\) for every \(j\). Hence (5) holds for this entire class.

If \(M\) is compact metrizable, every measure has total signed mass one and the displayed inequality holds with a uniform factor strictly greater than one, the finite interpolation and state-space argument in Section 3 also applies. For clarity, first use the disjoint bumps to impose the prescribed values on \(M\). Write \(b\) for the sum of the bumps and \(a\) for their sum weighted by the prescribed values. The remaining map \(g\mapsto(\Lambda_j((1-b)g))_j\) still maps the unit ball densely onto a set containing a slightly enlarged cube, by the same separation argument. The shift \((\Lambda_j a)_j\) is arbitrarily small. A convex set in finite dimensions contains the interior of its closure. Therefore the residual target is realized with \(\|g\|_\infty<1\). The function \(a+(1-b)g\) gives strict interpolation away from the designated points. In particular the bound persists for these examples with all finite-dimensional faces simplices and exact extension there.

The scalar and simultaneous bounds use the same two segments. In (5) the additional step is to cancel the other isolated outputs of a near norming image. Neither a claim of priority nor a lower bound for arbitrary spaces with finite interpolation alone is intended.


## 5. Later checks and improvements

[The scalar graph theorem](../Lean/NumericalAtomless.lean) now proves (3) in Lean for a sign density against a finite weakly regular Borel measure with null singletons. The first lower estimate for multiple constraints in (5) has been [improved to 9/20](../Lean/NumericalImproved.lean). [NumericalThreshold](NumericalThreshold.md) supplies operator witnesses below one half, with a separate paper argument on preservation of finite-dimensional faces.

