# A second gap for extension from faces of two-level polytopes

This note strengthens the even-dimensional estimate in [Quantitative, Sections 3 and 4](Quantitative.md). All dimensions are intrinsic. Let \(P\) be a two-level polytope of dimension \(d\). For a nonempty face \(F\), let \(\lambda(F,P)\) be the least number \(K\) such that each real affine \(u\) on \(F\) with \(|u|\le 1\) admits an affine extension \(v\) to \(P\) with \(|v|\le K\). Write \(\lambda(P)=\max_F\lambda(F,P)\). Different inputs may use different extensions.

**Theorem.** Every such \(P\) satisfies
\[
\lambda(P)\le \max(1,\lfloor d/2\rfloor).
\]
If \(d=2k\ge4\), then for each \(F\) exactly one of the following holds.

1. \(F\) is a simplex facet. There are two vertices \(x,y\notin F\) and binary affine extensions \(r_i\) of all its barycentric coordinates such that \(r_i(x)\ne r_i(y)\) for every \(i\). In this case \(\lambda(F,P)=k\).
2. Every input bounded by one extends with bound \(k-\tfrac12\).

In particular there is no extension constant in the open interval \((k-\tfrac12,k)\), either for a single face or for the whole polytope. The lower endpoint is a bound. Attainability of that endpoint is a separate question.

## Counting by selected vertices

Write \(m=\dim F\). Select \(m+1\) affinely independent vertices \(T\) of \(F\). Say \(B\subseteq T\) *hits* the binary functions if each affine function binary on the vertices of \(P\) and nonzero on \(F\) has value one somewhere on \(B\). The set \(T\) hits them. If no vertex can be removed, then for each \(i\in T\) some binary \(r_i\) is one at \(i\) and zero on \(T\setminus\{i\}\). They sum to one on \(F\). They are nonnegative there, so every point of \(F\) lies in the simplex spanned by \(T\). Consequently either \(|B|\le m\) is possible, or \(F\) is a simplex with all the indicated binary lifts.

For any affine \(f\ge0\) on \(F\) there is an extension \(L\) satisfying
\[
       0\le L\le \sum_{b\in B} f(b) \qquad\text{on }P .
\]
If \(f\) has no zero, subtract its minimum times the constant one. Otherwise, unless \(f\) vanishes identically, choose a facet of \(F\) containing its zero face. That facet is the trace of a facet of \(P\), so its normalized slack extends to a binary function \(r\) on the vertices of \(P\). Subtract \(c r\) where \(c\) is the smallest value of \(f\) at a vertex of \(F\) with \(r=1\). In both steps the number of positive vertex values decreases, and their sum over \(B\) decreases by at least the coefficient subtracted. Summing the ambient terms gives \(L\).

For \(|u|\le1\), apply this to \(f=(1+u)/2\) and \(1-f\), obtaining extensions \(L,R\) with respective upper bounds \(a,b\) and \(a+b=|B|\). If either bound is at most one, use \(2L-1\) or \(1-2R\) as appropriate. Otherwise put \(t=(b-1)/(a+b-2)\). The extension
\[
      t(2L-1)+(1-t)(1-2R)
\]
has absolute value bounded by \(1+2(a-1)(b-1)/(a+b-2)\le (a+b)/2\). This proves the dimension bound for every proper face admitting \(|B|\le d-1\), and the half-unit improvement in even dimension for all those faces. For \(F=P\) use \(u\) itself.

## The only remaining case

We now have a simplex facet \(F\) with \(d\) binary barycentric lifts. Let \(H\) be the vertices outside \(F\). The normalized height is zero on \(F\) and one on \(H\). Therefore all extensions of a given \(u\) have the same differences on \(H\), and we may center their values on \(H\) by adding a multiple of the height.

The sum of the \(r_i\) is one on \(F\), so is constant on \(H\). Thus the binary columns \((r_i(x))_i\), \(x\in H\), have constant weight. Their Hamming distances are even. For \(d\ge2\) this gives the exact formula
\[
  \lambda(F,P)=\max\left\{1,\ \tfrac12\max_{x,y\in H}
         \#\{i:r_i(x)\ne r_i(y)\}\right\}.
\]
Indeed use the extension \(\sum_i u(i)r_i\). The absolute difference on \(x,y\) is at most the displayed count, and assigning \(u(i)=r_i(x)-r_i(y)\) attains it. This proves the floor bound and the characterization. In the absence of complementary columns the bound on a simplex facet in even dimension improves further to \(k-1\).

For complementary columns the positive and negative differences occur \(k\) times each. Evaluating the previous identity on every affine input gives the spanning circuit in [Quantitative, equation (4)](Quantitative.md).

## Lean coverage

[WinterFrameBudget](../Lean/WinterFrameBudget.lean) constructs the determining set, the deletion alternative, and the positive extension with a sum bound. [WinterExtensionBound](../Lean/WinterExtensionBound.lean) verifies the mixing estimate and the floor bound, using the common column weight in the simplex case. [WinterIntrinsicBound](../Lean/WinterIntrinsicBound.lean) states the result for every ordinary nonempty face of any finite real convex hull, with inputs on the face's own affine span. It allows redundant generators and arbitrary codimension in the ambient space.

[WinterEvenExtremal](../Lean/WinterEvenExtremal.lean) and [WinterHalfGap](../Lean/WinterHalfGap.lean) prove the two alternatives on finite configurations of rank \(2k+1\). The theorem **TwoLevel.even_dichotomy** quantifies over all inputs in the second alternative and supplies an explicit obstructing input in the first. [WinterHamming](../Lean/WinterHamming.lean) proves existence of binary barycentric lifts on any simplex face and gives the exact Hamming formula as a test on every real threshold in **liftBound_iff_columns**.
