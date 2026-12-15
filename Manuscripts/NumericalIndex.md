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

