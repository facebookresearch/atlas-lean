# Levi's three-triangle bound for a projective line

Let $\mathcal L$ be a finite set of at least three distinct lines in the real
projective plane $\mathbb{RP}^2$, with no point common to all its lines. For
any $L \in \mathcal L$, at least three distinct triangular faces of the
arrangement each have a boundary edge contained in $L$.

## Depends on

- [Cells of a real projective line arrangement](real-projective-line-arrangement-cells.md)

## Proof depends on

- [Projective completion of an affine plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-completion-of-an-affine-plane.md)
- [Convex hull of a finite planar point set](../../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Triangles at infinity when the affine vertices are collinear](levi-collinear-affine-vertices.md)
- [Triangles at infinity from an affine hull vertex](levi-convex-hull-vertex-triangles.md)

## Expansion

Felsner takes $L$ as the line at infinity and forms the convex hull of the
arrangement vertices outside $L$. If the hull is a point or segment, use the
collinear case. Otherwise the hull is a polygon with at least three vertices;
the triangles at its vertices give the lower bound.

Derived here, not stated by the cited sources: The affine vertex set cannot
be empty, since then all the other lines would be parallel and would meet on
$L$ at their common point at infinity. In the polygon case, the triangles
counted at different hull vertices are distinct because each has just one
vertex outside $L$.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (pp. 69–70) for nontriviality and the affine chart, and §5.4, proof of Proposition 5.13 (p. 79), for the per-line bound in the straight-line case of Levi's theorem.
- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2, Step 4 (p. 13), the statement used there.
