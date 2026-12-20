# Incidence counts in a non-pencil projective line arrangement

Let $\mathcal L$ be a finite set of at least three distinct lines in the real projective plane, with no point common to all the lines. Let $V$, $E$ and $F$ count its vertices, edges and faces. For $k\ge2$, let $V_{2k}$ count the vertices on exactly $k$ lines of $\mathcal L$, each having $2k$ incident edge ends. For $j\ge3$, let $F_j$ count the faces with $j$ boundary edges. Then

$$
V=\sum_{k\ge2}V_{2k},\qquad F=\sum_{j\ge3}F_j,\qquad
E=\sum_{k\ge2} kV_{2k},\qquad 2E=\sum_{j\ge3} jF_j.
$$

## Depends on

- [Cells of a real projective line arrangement](../weighted-great-circle-arrangements/triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md)
- [Multiplicity of a point in a line arrangement](../../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/line-arrangements-in-the-projective-plane/multiplicity.md)

## Expansion

Equations (4.10) and (4.11) partition the vertices and faces: each vertex is on at least two lines, and the non-pencil arrangement has no face with fewer than three sides. For (4.20), each of the $k$ lines through a vertex contributes two edge ends, and each edge contributes two ends in the total. For (4.21), each edge belongs to two faces, so summing the face sizes counts it twice. Adding (4.20) and (4.21) gives (4.22):

$$
3E=\sum_{k\ge2} kV_{2k}+\sum_{j\ge3} jF_j.
$$

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §4, (4.10)–(4.11) and (4.20)–(4.22) (p. 214).
- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.2 (p. 73), the counts following Proposition 5.3 and the qualification excluding two-sided faces.
- B. Green and T. Tao, [*On sets defining few ordinary lines*](https://doi.org/10.1007/s00454-013-9518-9), Discrete Comput. Geom. 50 (2013), 409–468, §3 (pp. 426–427), for the vertex degrees, the two distinct faces at each edge, and the incidence counts (3.2)–(3.4) in the dual arrangement.
