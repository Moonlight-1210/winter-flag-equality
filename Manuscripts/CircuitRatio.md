# The extremal flag ratio for one affine dependence

*Research draft, 15 December 2026. The density and extremal arguments here are paper proofs. The even-dimensional examples for the extension norm have a [Lean verification](../Lean/WinterCircuit.lean).*

## 1. Statements

For a full-dimensional polytope $P\subset\mathbb R^d$ put
$$
  \rho(P)=\frac{(d!)^2 |P|\,|(P-P)^\circ|}{\mathcal F(P)}.
$$
Assume $P$ has exactly $d+2$ vertices. Remove all pyramid vertices, meaning those with zero coefficient in the unique affine dependence. Write the remaining relation as
$$
  \sum_{i=1}^p a_i x_i=\sum_{j=1}^q b_j y_j,
  \qquad \sum_i a_i=\sum_j b_j=1,\qquad a_i,b_j>0,\qquad 2\le p\le q.
$$
A side of size one would express a vertex as a convex combination of the others. Write $r=d+2-p-q$ and $D=p+q-2$.

**Extremal theorem.** For each fixed $p,q,r$, the ratio is maximized precisely when $a_i=1/p$ and $b_j=1/q$. For fixed $D\ge2$ the unique maximizing affine class is the $r$-fold pyramid over the free sum of a segment and a $(D-1)$-simplex with their barycentres identified. If $U_j$ are independent uniform variables on $[-1/2,1/2]$, the maximal ratio is
$$
   M_D=(1+1/D)\left(1-2\,\mathbb E\left|D^{-1}\sum_{j=1}^D U_j\right|\right).
$$
In particular the statement for nonpyramids uses $D=d$. If $p\ge3$, the universal bound is $6/\sqrt{42}<25/27$, while $M_D\ge25/27$ for all $D$. The latter numerical separation is useful for identifying the type, with no claim that the two separating constants are sharp.

**Near equality.** For a sequence with $D\to\infty$, $\rho\to1$ holds exactly when eventually $p=2$, the two coefficients on that side tend to $1/2$, and the largest coefficient on the other side tends to zero. For every such sequence the worst norm of extending individual affine functions from faces tends to **three**. In particular, vanishing *relative* flag deficit does not force nearly isometric affine extension uniformly in the dimension. The effect already occurs among the maximizers for nonpyramids.

## 2. The one-dimensional density

Let $f$ be the density of $\sum_i a_i U_i-\sum_j b_j V_j$, with all variables independent and uniform on $[-1/2,1/2]$. We claim
$$
 \frac{(d!)^2 |P|\,|(P-P)^\circ|}{(d+1)!}=f(0),\qquad
 \frac{\mathcal F(P)}{(d+1)!}=\frac{pq}{p+q-1}.                 \tag{1}
$$

Write $L$ for the absolute determinant of the augmented vertex matrix with the column for $y_q$ deleted, using augmented columns $(1,x)$. All maximal minors are proportional, in absolute value, to the absolute coefficients of the dependence, by cofactor expansion. Deleting in turn each negative column gives a triangulation. Indeed in any nonnegative barycentric representation add the relation until one negative-side coefficient first vanishes. The resulting representation is unique since two representations differ by a multiple of that relation. Ties occur on lower-dimensional common faces. Hence $d!|P|=L/b_q$.

Let $E(P)$ be the body of affine functions with values in $[0,1]$, in coordinates consisting of the constant and linear coefficients. Evaluating on all vertices except $y_q$ has Jacobian $L$. The remaining value belongs to $[0,1]$ precisely when the corresponding centered partial sum is between $-b_q/2$ and $b_q/2$. Convolution with the last uniform density gives $L|E(P)|=b_q f(0)$. Finally $|E(P)|=|(P-P)^\circ|/(d+1)$ by integrating the allowed length of constant terms, or by the centered version of [Lian–Xue, Lemma 2.1](https://arxiv.org/pdf/2610.34396#page=2). This proves the first identity, also for pyramid vertices.

On the core a nonzero nonnegative affine slack must be positive at some vertex on each side by the relation. Conversely any specified opposite pair supports such a slack, with the two positive values proportional to the reciprocal weights. Indeed the relation is the only constraint on the vertex values. Thus the core has exactly $pq$ facets, each a simplex on $D$ vertices, giving $pqD!$ flags. A pyramid over an $m$-body multiplies its flag count by $m+2$, according to the first rank at which its apex enters a flag, including the possibility of starting at the apex. This gives the second identity. In particular $\rho$ is pyramid invariant.

## 3. Equalization with strictness

The peakedness principle for weighted sums goes back to [Proschan (1965)](https://doi.org/10.1214/aoms/1177699798). Here we give the short strict argument at zero because weak majorization alone would leave a gap in the equality statement.

Replace any two unequal weights on one side by their average. Write the original pair as $a>b>0$, $t=a+b$. For $0<x<t/2$ the probability of being outside $[-x,x]$ for the pair sum is
$$
 \begin{cases}
  1-2x/a,&x\le (a-b)/2,\\
  (t/2-x)^2/(ab),&x\ge (a-b)/2.
 \end{cases}
$$
At fixed $t,x$ this is continuous and strictly increasing in $a\in[t/2,t)$. Equalizing therefore strictly increases the probability of every such centered interval.

The remaining variables have a symmetric continuous density $g$, nonincreasing on the positive axis and strictly decreasing from the end of its central plateau to its support endpoint. For widths $c_j$, total $T$ and maximum $c_*$, the plateau ends at $(c_*-T/2)_+$. For two variables this is the trapezoid formula. For the induction, convolve the previous density $h$ of total width $S$ with a uniform of width $c$. At $0<x<(S+c)/2$ the derivative is $(h(x+c/2)-h(|x-c/2|))/c$. Its vanishing intervals come from both points lying in the plateau or both outside the support, giving exactly the asserted new plateau.

Here $T=2-t\ge t$ and $c_*<1$, so the plateau ends strictly before $t/2$. Integrating centered interval probabilities against the nonnegative Stieltjes measure $-dg$ on the positive axis shows that the density of the full sum at zero strictly increases. Repeatedly averaging a largest and a smallest weight on each side converges to the uniform weights since the sum of squared deviations decreases by half the squared spread. Continuity follows by conditioning on one nonvanishing uniform summand, with no mass at either endpoint. Thus the uniform pair of lists gives the unique maximum. The normalized relation determines the affine class by deleting one nonzero column to obtain an affine basis.


## 4. Which sign pattern wins?

Suppose $p=2$ with uniform weights on each side. The sum of two uniforms of width $1/2$ has density $2-4|x|$ on $[-1/2,1/2]$. Formula (1) immediately gives $M_q$. A symmetric unimodal density is a mixture of centered uniform densities. In this case, if $g$ is its density on the positive axis, the mixing law of the half-width $R$ is $-2r\,dg(r)$ by integration by parts. Thus
$$
 \mathbb E|X|=\mathbb E R/2\le\sqrt{3\mathbb E X^2}/2
$$
for the average $X$ of the $q$ uniforms. Its variance is $1/(12q)$. Hence for $z=1/\sqrt q$,
$$
 M_q\ge (1+z^2)(1-z/2)
       =25/27+(3z-1)^2(4-3z)/54\ge25/27.                        \tag{2}
$$

If $p,q\ge3$ and $q\ge4$, use [Ball's cube slicing theorem](https://doi.org/10.1090/S0002-9939-1986-0840631-0) for the unit-volume cube. The density at zero is its central section volume divided by the Euclidean length of the coefficient vector, by linear slicing. Thus
$$
 \rho\le\frac{p+q-1}{pq}\sqrt{\frac{2}{1/p+1/q}}
       \le\frac6{\sqrt{42}}<\frac{25}{27}.                     \tag{3}
$$
The expression decreases in each variable. For example the logarithmic derivative of its square with respect to $p$ is $2/(p+q-1)-1/p-1/(p+q)<0$. The final strict comparison follows from $36\cdot27^2<42\cdot25^2$. If $p=q=3$ use Section 3 and evaluate the uniform density at zero. Inclusion-exclusion in the six-dimensional cube gives $3(3^5-6\cdot2^5+15)/5!=33/20$, hence $\rho\le11/12$. This proves the extremal theorem. In particular $M_2=1$, $M_3=35/36$ and $M_4=23/24$.

For reference the expectation in the maximum can be computed without integration:
$$
 \mathbb E\left|q^{-1}\sum_{j=1}^q U_j\right|
 =\frac{2}{q(q+1)!}
   \sum_{j=0}^{\lfloor q/2\rfloor}(-1)^j\binom qj(q/2-j)^{q+1}. \tag{4}
$$
Indeed the integral over $[0,1]^q$ of $(q/2-\sum t_i)_+$ is given by removing the pieces $t_i>1$ from the corresponding orthant integral. The shift by one in each of $j$ selected coordinates gives the summand. Symmetry accounts for the factor two.

## 5. A quantitative inverse statement

For $p=2$ write $a_1=1/2+e$, $a_2=1/2-e$ with $0\le e<1/2$. Put $X=\sum b_j V_j$ and $m=\mathbb E\max(e,|X|)$. The trapezoid formula gives the exact identity
$$
   1-\frac{\rho}{1+1/q}=\frac{2m-4e^2}{1-4e^2}.
$$
The right side lies between $m$ and $2m$ because $e\le m\le1/2$. Also
$$
   \max(e,\|b\|_2/6)\le m\le e+\|b\|_2/4.
$$
For the upper bound use the mixture argument in Section 4. For the lower bound independence gives $\mathbb E X^4\le3(\mathbb E X^2)^2$ by expanding the fourth moment, since the corresponding bound holds for each uniform. Hölder gives $\mathbb E X^2\le(\mathbb E|X|)^{2/3}(\mathbb E X^4)^{1/3}$ and $\mathbb E X^2=\|b\|_2^2/12$. This proves the estimates. Now $\|b\|_\infty\le\|b\|_2\le\sqrt{\|b\|_\infty}$. Together with (3) and the $3,3$ case, this proves the near-equality assertion on the coefficients. At the maxima the central limit theorem and the uniformly bounded second moments of the standardized sums give
$$
       \lim_{D\to\infty}\sqrt D(1-M_D)=\sqrt{2/(3\pi)} .
$$

## 6. Exact extension, including a simultaneous operator

Use the notation of [the extension note](Quantitative.md), with $\lambda_{\rm lin}$ the infimum of the norms of linear right inverses to restriction. For any nonempty face $F$ let $s$ be the total mass of coefficients **outside** $F$, taking absolute values and counting pyramid coefficients as zero. If $s=0$ every function extends linearly with no norm increase by assigning zero to the missing pyramid vertices. Otherwise
$$
 \lambda(F,P)=\lambda_{\rm lin}(F,P)=\max\{1,(2-s)/s\}.          \tag{5}
$$
Indeed the prescribed values on $F$ are arbitrary, since the relation has a nonzero coefficient outside. Their signed weighted sum $c$ has maximum absolute value $2-s$ on the unit ball. The remaining values must cancel it. Taking the value $-c/s$ times the coefficient sign at each outside vertex does so, linearly in the input, and attains the lower bound from the triangle inequality.

Every face missing part of the core misses at least one vertex on each side by testing an exposing slack. Every opposite pair can be omitted alone. Thus the worst constant is
$$
      \lambda(P)=\frac{2}{\min_i a_i+\min_j b_j}-1,
$$
also for simultaneous extension on each face. This proves the limit three. At the ratio maximizer with $D=q$ it equals $(3D-2)/(D+2)$. In the other direction, for the balanced free sum of two $k$-simplices it equals $k$, saturating the dimension bound in dimension $2k$. In fact the opposite-pair slacks show that two-levelness holds exactly when every $a_i=b_j$, hence exactly in the balanced uniform case, allowing pyramids. The explicit [Lean construction](../Lean/WinterCircuit.lean) uses $0$, the $2k$ standard basis vectors and the vector with $k$ ones and $k$ minus ones.

## 7. Scope and priority

The affine-dependence description, the triangulation, cube densities, peakedness and cube slicing are established tools. [Winter](https://arxiv.org/abs/2610.09990) supplies the general upper bound, and the total effect volume identity has the precedent cited in Section 2. The questions for separate priority review concern the normalized ratio optimization over all sign patterns and its inverse statement with the extension limit. This note does not give a stability theorem for arbitrary numbers of vertices.
