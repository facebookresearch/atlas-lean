# Euler's formula for real projective line arrangements

Let $\mathcal L$ be a finite set of at least two distinct lines in the real projective plane. If $V$, $E$ and $F$ are the numbers of vertices, edges and faces of its arrangement, respectively, then $V-E+F=1$. This includes the case in which all the lines pass through one point.

## Depends on

- [Cells of a real projective line arrangement](../weighted-great-circle-arrangements/triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md)

## Proof depends on

- [Spherical great-circle arrangements](../weighted-great-circle-arrangements/great-circle-arrangements.md)
- [Euler's formula for graphs drawn on the sphere](../weighted-great-circle-arrangements/euler-formula-for-spherical-multigraphs.md)

## Expansion

Felsner proves the formula by inserting the lines one at a time, starting with two lines, one vertex, two edges and two faces.

Derived here, not stated by the cited sources: alternatively, lift the arrangement to great circles by the antipodal quotient $S^2\to\mathbb{RP}^2$. The lifted arrangement is a finite connected crossing-free drawing, since each pair of great circles meets at vertices. The antipodal map pairs the vertices. Each open edge arc is in one of the open semicircles complementary to an antipodal pair of vertices on its circle, so it is paired with a distinct arc. A spherical face has a fixed side of every great circle; the intersection of those open hemispheres is connected, since it contains the normalized line segment between any two of its points. The antipodal map reverses all those sides, so it pairs distinct faces. The open cells downstairs are exactly these pairs, giving $2V-2E+2F=2$ by spherical Euler.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (pp. 69–71), the arrangement terminology and antipodal model, and §5.2, Proposition 5.3 (p. 73), the Euler identity including its two-line base case.
- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §4, (4.3) (p. 214), the identity for a non-pencil arrangement.
