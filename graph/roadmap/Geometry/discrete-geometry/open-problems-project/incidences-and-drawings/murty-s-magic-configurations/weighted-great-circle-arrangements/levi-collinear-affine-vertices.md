# Triangles at infinity when the affine vertices are collinear

Let $\mathcal L$ consist of $n \ge 3$ distinct lines in $\mathbb{RP}^2$, not
all through one point. For $L \in \mathcal L$, take $L$ as the line at
infinity and let $V_L$ be the set of arrangement vertices in the real affine
plane $\mathbb{RP}^2 \setminus L$. Suppose $V_L$ is nonempty and is contained
in an affine line, allowing the case that $V_L$ is a single point. The
projective arrangement has exactly $2n-2$ triangular faces in total, at least
three of which have a boundary edge contained in $L$.

## Depends on

- [Cells of a real projective line arrangement](real-projective-line-arrangement-cells.md)
- [Projective completion of an affine plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-completion-of-an-affine-plane.md)

## Proof depends on

- [Two distinct lines meet in their cross product](../../../../../../AlgebraicGeometry/varieties-and-projective-geometry/line-arrangements-in-the-projective-plane/eq-cross-iff.md)

## Expansion

Felsner separates the point and collinear possibilities from the polygonal
hull case, giving the total $2n-2$ for a degenerate hull. The total is a count
for the whole arrangement, not for the specified line.

Derived here, not stated by the cited sources: For one affine vertex, count
the sectors of the pencil through it. For two or more collinear affine
vertices, first show that their common line belongs to the arrangement and
all other affine lines are parallel transversals to it. Count the triangles
on the common line, and use the two extreme transversals to count those with
an edge at infinity.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (pp. 69–70) for nontriviality and the affine chart, and §5.4, proof of Proposition 5.13 (p. 79), for the degenerate-hull count and the per-line conclusion.
