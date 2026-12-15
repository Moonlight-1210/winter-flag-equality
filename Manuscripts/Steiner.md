# Absorbing angles in a five-dimensional CL-space

## A direct test of an implication

The last assertion in Proposition 2 of [Martini, Swanepoel and de Wet, arXiv:1108.5046, p. 4](https://arxiv.org/pdf/1108.5046#page=4) would require an absorbing angle in any real CL-space to have antipodal unit rays. Here is a counterexample to that assertion as printed in the linked preprint. The calculation does not require a dual characterization of absorbing angles. Priority of this observation and the status of any subsequent corrections remain open.

Give the five-dimensional real space
$$
 X=\{x\in\mathbb R^6:\textstyle\sum_{i=1}^6 x_i=0\}
$$
the supremum norm. Its ball is the central section of the cube. A vertex cannot have two coordinates strictly between the endpoints, since they could be perturbed oppositely. If five coordinates are signs, the remaining one is an odd integer of modulus at most one. Thus every vertex has all coordinates in $\{-1,1\}$. The defining inequalities show that each facet lies on a coordinate hyperplane $x_i=\pm1$ and equals the corresponding section. The facet and its negative therefore contain all vertices between them. Their convex hull is the ball, precisely the CL property used on page 4.

For $0\le t\le1$ take
$$
 p=(1,1,-t,-t,t-1,t-1),\qquad q=(-t,-t,1,1,t-1,t-1).
$$
Both vectors are unit and $\|p-q\|=1+t$. Let $f,g,h$ be the averages on the first, middle and last successive pairs of coordinates. Each has norm at most one and $f+g+h=0$ on $X$. For any $z\in X$,
$$
 \|p-z\|+\|q-z\|+\|z\|\ \ge\ f(p-z)+g(q-z)+h(-z)=2.
$$
Equality holds at zero. This is the three-terminal minimizing condition for an absorbing angle. Indeed any tree spanning the three points has a branching point, possibly a terminal, whose distances to the terminals sum to at most the length of the tree. Conversely the three segments from any point give a connected competitor. Thus each $t<1$ violates the conclusion. Substitution of $z=p$ shows that 1 is the smallest possible distance in any norm. Even the endpoint $t=0$ has two distinct unit vectors.

The step in the cited proof that needs attention concerns a proper face $F$ lying in a facet $F'$. A vertex outside $F$ may still lie in $F'$. The CL property only forces vertices outside $F'$ into $-F'$.

[WinterCLExample](../Lean/WinterCLExample.lean) proves **index_one** for every nontrivial even-coordinate zero-sum space and **example_family** for this entire interval. Lean checks the numerical index, both norms, the distance and the inequality for every $z$. The facet and tree arguments above are elementary paper arguments.

## A related geometric lemma

Suppose $K=-K$ is compact convex. Assume that two convex faces containing $x,y$ must meet whenever $x-y\in K$. For polytopes this means any two disjoint nonempty faces have distance strictly greater than one in the norm with ball $K$ on its span. For every extreme point $v$,
$$
 K\cap(v+K)=\tfrac12(v+K).
$$

To see this, take an extreme point $x$ of the intersection. The smallest faces containing $x$ and $x-v$ meet at some $w$. They also contain $v$ and $-v$, respectively, by applying the assumption to singleton faces. Put $y=(v+w)/2$. Then $y$ and $y-v$ belong to the respective smallest faces. Hence one can extend the segment from $y$ through $x$ a little inside both sets at once. Extremality forces $x=y$. Closed convex generation by extreme points proves the forward inclusion, and convexity and symmetry give the reverse inclusion.

[WinterRadialFace](../Lean/WinterRadialFace.lean) and [WinterVertexLens](../Lean/WinterVertexLens.lean) check the minimal-face argument and the forward inclusion. The reverse inclusion is immediate by taking midpoints. For the classical relation of disjoint faces, CL-spaces and the three-ball intersection property, compare [Å. Lima, Theorems 5.1 and 5.4](https://doi.org/10.1007/BF02384471). In particular the obstruction obtained by averaging two vertex lists in the CL case has a classical antecedent. A full equivalence between the Steiner condition and the Hanner property is outside the formal claims of this note.
