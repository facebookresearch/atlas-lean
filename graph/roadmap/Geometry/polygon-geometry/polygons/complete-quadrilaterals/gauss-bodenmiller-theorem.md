# Gauss–Bodenmiller theorem

Let $\ell_1, \ell_2, \ell_3, \ell_4$ be four lines in the Euclidean plane, no two parallel and no three through a common point, and for $i \ne j$ let $P_{ij} = P_{ji}$ be the intersection point of $\ell_i$ and $\ell_j$. The six points $P_{ij}$ are pairwise distinct. Let $\sigma_1$, $\sigma_2$ and $\sigma_3$ be the circles with diameters $P_{12} P_{34}$, $P_{13} P_{24}$ and $P_{14} P_{23}$, the three diagonals of the complete quadrilateral. Write $L_{ij}$ for the set of points with equal power with respect to $\sigma_i$ and $\sigma_j$, the power of $X$ with respect to a circle with center $O$ and radius $r$ being $|XO|^2 - r^2$. The centers of the three circles are pairwise distinct, and the circles are coaxal: $L_{12} = L_{13} = L_{23}$.

The centers are distinct because two diagonals with a common midpoint would make a parallelogram whose sides lie on the four lines, two of them parallel. By the radical axis theorem the common set is a line, and since the centers of coaxal circles are collinear, the theorem implies the [Newton–Gauss line](newton-gauss-line.md).

Proof sketch: let $H$ be the orthocenter of the triangle of three of the lines, say $\ell_1, \ell_2, \ell_3$, with vertices $P_{12}, P_{13}, P_{23}$. Each diagonal joins a vertex of this triangle to a point on the opposite side line ($P_{34} \in \ell_3$, $P_{24} \in \ell_2$, $P_{14} \in \ell_1$), so by Thales its circle passes through the foot of the altitude from that vertex, and the power of $H$ with respect to it is the signed product of the two altitude segments through $H$. These three products are equal, so $H$ lies on $L_{12} \cap L_{13}$. At least two of the four orthocenters are distinct: if the orthocenters of the triangles of $\ell_1, \ell_2, \ell_3$ and of $\ell_1, \ell_2, \ell_4$ were one point $H \ne P_{12}$, the line $P_{12} H$ would be perpendicular to both $\ell_3$ and $\ell_4$; so a common orthocenter of all four triangles would equal $P_{12}$ and, by the same argument, $P_{34}$, which differ. Two distinct points of equal power determine the line $L_{12} = L_{13}$, and then $L_{23} = L_{12}$.

## Depends on

None among the pages; the circles and the sets $L_{ij}$ are defined in the statement.

## Proof depends on

- [Radical axis theorem](../../../euclidean-geometry/circles-and-conics/radical-axes-and-coaxal-circles/radical-axis-theorem.md): each $L_{ij}$ is a line, so two distinct points of equal power determine it.
- [Coaxal circles criterion](../../../euclidean-geometry/circles-and-conics/radical-axes-and-coaxal-circles/coaxal-circles-criterion.md): $L_{12} = L_{13}$ forces $L_{23} = L_{12}$.

## Sources

- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §§267–268, pp. 171–172 (the orthocenter of each triangle of the complete quadrilateral has equal power with respect to the circles on the three diagonals as diameters; theorem of Gauss and Bodenmiller: these circles are coaxal, and the four orthocenters are collinear on their radical axis).
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 8.4, Problems 1 and 2.
- E. W. Weisstein, *Gauss–Bodenmiller theorem*, MathWorld, <https://mathworld.wolfram.com/Gauss-BodenmillerTheorem.html>.
