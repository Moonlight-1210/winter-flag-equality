# Finite checks for the marked classification

The scripts use only the Python standard library. Run in this directory with Python 3.12.

```powershell
python AuditGraphs.py
python AuditSimplex.py
```

The saved outputs are [graphs.txt](graphs.txt) and [systems.txt](systems.txt). Assertions must be enabled. These are checks of the [classification argument](../../Manuscripts/SimplexObstructions.md), independent of the Lean verifier.

* The first script generates unlabeled simple graphs on 4 through 7 vertices by adjoining one vertex at a time and comparing canonical forms within degree classes. It checks the rule on every graph with a matching of size two and no isolated vertices. It separately enumerates the half-integral extreme slacks, detects when scaling cannot give a binary row, and checks the remaining face lattices for the two-row obstruction. The counts of all graph types before filtering are 11, 34, 156 and 1044.
* The second script tests bipartite graphs through 8 vertices. The color classes are distinguished and the smaller side comes first, so these counts can differ from the uncolored counts. Finally it enumerates systems of triples on 6 through 9 coordinates with two prescribed disjoint triples, full coverage and pair intersections of size zero or two. It checks for each component either a common two-coordinate core or a fractional extreme slack using the omitted sites.
* The incidence checker forms each facet by its vertex bitset. Maximal proper traces give all lower covers. It tests the ambient row incidence criterion on those covers. It skips faces on at most five vertices and covers whose lower face has fewer than four vertices, using the small-dimension sharpness theorem. No floating-point arithmetic is used.

The tests rely on the vertex and slack representations and on the proved incidence test. They do not independently verify the continuous volume formula or every step of the paper classification.
