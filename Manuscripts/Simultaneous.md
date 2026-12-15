# Individual and linear extensions from a simplex facet

Fix a two-level polytope \(P\) and a simplex facet \(F\) with vertices indexed by \(I\). Write \(d=|I|=\dim P\) and let \(H\) be the set of vertices outside \(F\). The case \(d=1\) is allowed. Write \(A(P)\) for the real affine functions on the affine span of \(P\), with the supremum norm on \(P\). Evaluation at the vertices identifies \(A(F)\) with \(\ell_\infty^I\).

Let \(\lambda\) denote the least uniform norm bound for extending the inputs in the unit ball of \(A(F)\) one at a time. Let \(\Lambda\) denote the least operator norm of a linear right inverse to restriction \(A(P)\to A(F)\). A right inverse is allowed to send the constant one to a function taking negative values outside \(F\).

## Two exact formulas

Write \(g\) for the affine height, zero on \(F\) and one on \(H\). Choose binary affine lifts \(r_i\) of the barycentric coordinates of \(F\). They exist because the facet opposite \(i\) in \(F\) is the intersection of \(F\) with an ambient facet. Its normalized slack gives the required lift. For a point facet use the constant one. Put
\[
   b(x)=(r_i(x))_{i\in I},\qquad B=\{b(x):x\in H\}\subseteq\{0,1\}^{I}.
\]
Every difference of lifts vanishes on \(F\) and is thus a multiple of \(g\). Changing lifts translates all the columns by the same vector. Their weights are constant since \(\sum_i r_i=1\) on \(F\). Let \(D=\max_{x,y\in H}\|b(x)-b(y)\|_1\) and \(R=\min_{c\in\mathbb R^I}\max_{x\in H}\|b(x)-c\|_1\). Clipping \(c\) coordinatewise to \([0,1]\) never increases the objective, so the minimum exists.

**Proposition.** The two costs are
\[
   \boxed{\lambda=\max(1,D/2),\qquad\Lambda=\max(1,R).}
\]

Indeed an input \(u=(u_i)\) has extensions precisely of the form
\(\sum_i u_i r_i-tg\). For each single input we may choose \(t\) to center the interval of values on \(H\). Its length is
\[
   \max_{x,y\in H} \langle u,b(x)-b(y)\rangle .
\]
The largest length for \(\|u\|_\infty\le1\) is \(D\), attained by the signs of the differences in a maximizing pair. This proves the first formula. For a linear right inverse the scalar \(t\) is a linear functional on \(\mathbb R^I\), hence equals \(\langle c,u\rangle\) for a single vector \(c\). Conversely every \(c\) gives a linear right inverse. At \(x\in H\) the resulting functional is represented by \(b(x)-c\) and has norm \(\|b(x)-c\|_1\). Evaluation at a bottom vertex has norm one. Taking the maximum and minimizing over \(c\) proves the second formula.

In particular the common column weight \(w\) gives \(\Lambda\le\max(1,\min(w,d-w))\) by using the zero and one centers. Thus the upper bound \(\max(1,\lfloor d/2\rfloor)\) also holds for linear extension from simplex facets. The argument does not address linear extensions from arbitrary faces.

## A common extremal configuration

**Theorem.** If \(d=2k\ge4\), then
\[
    \Lambda=k \quad\Longleftrightarrow\quad
    \lambda=k \quad\Longleftrightarrow\quad
    b(x)+b(y)=\mathbf1\ \text{ for some }x,y\in H .
\]

The second equivalence follows from the diameter formula. A complementary pair forces the radius to be at least \(k\), and the center \(\mathbf1/2\) always gives the reverse inequality. It remains to prove a strict improvement for the linear bound when no pair is complementary. The only case requiring proof is \(w=k\).

For \(x\in H\) consider the affine point
\[
   p_x=x+\sum_{i\in I}(1-2r_i(x))\,i ,
\]
where \(i\) now denotes the corresponding vertex. The coefficients in the sum add to zero. Thus \(g(p_x)=1\) and \(r_i(p_x)=1-r_i(x)\) for all \(i\). If \(p_x\) belonged to \(P\), its convex representation would use only vertices of \(H\) having this complementary column, which is impossible.

Pick a normalized facet slack \(u\) with \(u(p_x)<0\). It is binary on the vertices, so the affine expression for \(p_x\) implies \(u(p_x)\le-1\). Use the binary vector \(c_x=(u(i))_{i\in I}\) as a center. Since \(u-\sum_i u(i)r_i\) is constant on \(H\), direct expansion gives, for every \(z\in H\),
\[
\begin{aligned}
 \|b(z)-c_x\|_1
 &= k+\sum_i u(i)-2\sum_i u(i)r_i(z)\\
 &= k+u(p_x)+u(x)-2u(z).
\end{aligned}
\]
This is at most \(k\) everywhere and at most \(k-1\) at \(z=x\). By convexity the average of these centers has radius at most \(k-1/|H|\). This proves strictness. The proof uses the fact that the columns belong to an actual two-level polytope. A generic collection of fixed-weight binary vectors need not have the same implication.

For example take the four words \(000,011,101,110\) and append to each its bitwise complement. The resulting words have weight three and pairwise distance four. Their centroid is \(\mathbf1/2\), and their average distance to any point of the unit cube is three. Hence \(R=3>D/2\). The theorem rules out this set of words as the columns of a two-level polytope with a simplex facet.

## Formal scope

[WinterHamming](../Lean/WinterHamming.lean) constructs the binary barycentric lifts and proves the first formula for each real threshold. [WinterSimultaneous](../Lean/WinterSimultaneous.lean) defines linear right inverses on all vertex data of the simplex and proves the second formula in the same threshold form. [WinterLinearExtreme](../Lean/WinterLinearExtreme.lean) proves the common extremal criterion. It uses [WinterCartesian](../Lean/WinterCartesian.lean) to realize any normalized evaluation taking binary values on every binary affine coordinate. Its averaging argument formalizes strict improvement. The explicit fraction \(1/|H|\) above is a paper estimate. The formulas derive directly from duality between \(\ell_1\) and \(\ell_\infty\). The issue of priority for the extremal implication is separate.
