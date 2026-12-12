# Prismatoidal formula

Let $h > 0$ and let $P \subset \mathbb{R}^3$ be a convex polytope with nonempty interior, all of whose vertices lie in the two planes $\{z = 0\}$ and $\{z = h\}$, each containing at least one vertex. For $0 \le t \le h$ let $a(t)$ be the area (two-dimensional Lebesgue measure) of the section $P \cap \{z = t\}$, and put $A_1 = a(0)$, $A_2 = a(h/2)$, $A_3 = a(h)$. Then

$$
\operatorname{vol}(P) = \frac{h}{6}\,\bigl(A_1 + 4A_2 + A_3\bigr).
$$

The bases may be degenerate ($A_1$ or $A_3$ may be $0$, as for a pyramid or a wedge), so the formula covers prisms, pyramids, frusta and wedges.

For the decomposition proof, choose an interior point of the midsection and join it to the faces. The two base pyramids contribute $h(A_1+A_3)/6$. Each lateral-face pyramid contributes $2h/3$ times the area of its triangular slice in the midsection; these slices partition the midsection, giving the remaining $2hA_2/3$. The cited sources prove this contribution for triangular and trapezoidal lateral faces.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the polytope $P$ and its vertices.

The areas of its sections by horizontal planes are defined in the statement.

## Proof depends on

- [Volume of a simplex from a determinant](../../area-and-volume/simplex-volumes-and-cayley-menger/simplex-volume-determinant.md): volumes of the tetrahedra in a triangulated pyramid.

## Expansion

A sound expansion follows the pyramid decomposition in Halsted's Art. 82 and Gardner's Notes 6.6S.C–F. It supplies the face triangulations and finite-additivity lemmas, the triangular- and trapezoidal-face volume computations, and the partition of the midsection into the corresponding triangles. It handles point and segment bases separately, retaining the nonempty-interior hypothesis on the solid.

## Sources

- G. B. Halsted, [*Metrical Geometry: An Elementary Treatise on Mensuration*](https://archive.org/details/metricalgeometry00halsuoft), 4th ed., Ginn & Co., Boston, 1890: §(O), Definitions XXXIII–XLI (pp. 98–101), defines prismatoids and includes segment bases, tetrahedra and wedges; Art. 82 (pp. 101–103), "To find the volume of any prismatoid", states $D=\frac16 a(B_1+4M+B_2)$ and proves it by pyramid decomposition. Art. 99 (p. 121) and case (3) (p. 128) also cover pyramids.
- R. Gardner, [*Supplement. The Volume of a Prismatoid*](http://faculty.etsu.edu/gardnerr/3040/Notes-Eves6/Eves6-6-6-supplement.pdf), Math 3040 lecture notes, East Tennessee State University, Notes 6.6S.A–G: the formula for a polyhedron whose vertices lie in two parallel planes, with a decomposition proof for convex midsections and degenerate bases.
