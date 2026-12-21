# Double vertices of a non-pencil projective line arrangement

Let $\mathcal L$ be a finite set of at least three distinct lines in the real projective plane, with no point common to all the lines. For $k\ge2$, let $V_{2k}$ count the vertices on exactly $k$ lines, or equivalently with $2k$ incident edge ends. For $j\ge3$, let $F_j$ count the faces with $j$ boundary edges. Then the number $V_4$ of vertices on exactly two lines satisfies

$$
V_4=3+\sum_{k\ge4}(k-3)V_{2k}+\sum_{j\ge4}(j-3)F_j.
$$

## Depends on

- [Cells of a real projective line arrangement](../weighted-great-circle-arrangements/triangles-in-arrangements-of-projective-lines/real-projective-line-arrangement-cells.md)
- [Multiplicity of a point in a line arrangement](../../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/line-arrangements-in-the-projective-plane/multiplicity.md)

## Proof depends on

- [Euler's formula for real projective line arrangements](euler-formula-for-projective-line-arrangements.md)
- [Incidence counts in a non-pencil projective line arrangement](projective-line-arrangement-incidence-counts.md)

## Expansion

Multiply the Euler identity (4.3) by three. Substitute (4.10) for the vertex total, (4.11) for the face total, and (4.22) for $3E$. This gives

$$
3=\sum_{k\ge2}(3-k)V_{2k}+\sum_{j\ge3}(3-j)F_j.
$$

The coefficient of $V_4$ is $1$, those of $V_6$ and $F_3$ are zero, and all the remaining terms are nonpositive. Isolating $V_4$ gives (4.4).

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §4, (4.10)–(4.11), (4.20)–(4.22) and (4.3) (p. 214), and (4.4) (p. 215).
- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.2 (p. 73), the calculation of $Y=3$ after Proposition 5.3.
