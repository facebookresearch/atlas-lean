# Straightedge-and-compass point constructions

Let $S$ be a finite set of points of $\mathbb R^2$ containing at least two distinct points. A finite straightedge-and-compass construction from $S$ starts with these marked points and repeatedly performs one of the following operations:

1. Draw the complete line through two distinct marked points.
2. Draw the circle centered at one marked point and passing through a different marked point.
3. Mark a point in the intersection of two previously drawn curves, provided that their intersection is nonempty and finite.

Here a curve is a line or a circle. Coincident lines or circles therefore do not allow arbitrary points to be marked; tangencies, which give a single intersection, are permitted. Either point of a two-point intersection can be marked. No other arbitrary-point or limiting operation is allowed. The compass in operation 2 need not preserve its opening when moved.

Write $C(S)$ for the set of points that can occur after finitely many such operations. A line is specified by two distinct constructed points; a circle is specified by its constructed center and a constructed point on it.

## Related models

Constructions using only circles have a separate [compass-only point closure](../one-instrument-constructions/compass-only-point-constructions/compass-only-point-constructions.md).

For the normalized initial set $U=\{(0,0),(1,0)\}$, this definition distinguishes the geometric procedure from the algebraic definition of a [constructible real number](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md).

For the corresponding closed-set predicate and least-closed-set characterization, see [closure under the marking rules](is-straightedge-and-compass-closed.md) and [constructible points as the least closed set](mem-constructible-points-iff-and-inducti.md).

## Sources

- Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html), remixed by Oscar Levin, Annual Remixed Edition 2020, §8.1.3 “Constructible Numbers”, for finite straightedge-and-compass constructions and the line/circle intersection operations. Its distance-transfer compass convention agrees with the collapsing-compass convention used here by Euclid, *Elements*, Book I, [Proposition 2](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI2.html) (D. E. Joyce's edition and guide); see also Godfried Toussaint, *A new look at Euclid's second proposition*, *The Mathematical Intelligencer* 15(3) (1993), 12–23.
- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §2, for finite point derivations. Their compass transfers a marked distance; the circle rule here uses its center and a marked point on it.
