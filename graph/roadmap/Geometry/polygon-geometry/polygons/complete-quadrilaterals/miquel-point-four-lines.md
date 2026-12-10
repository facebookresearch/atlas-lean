# Miquel point of four lines

Let $\ell_1, \ell_2, \ell_3, \ell_4$ be four distinct lines in the Euclidean plane $\mathbb{R}^2$, and for $i \ne j$ let $P_{ij} = P_{ji}$ be a point of both $\ell_i$ and $\ell_j$, such that the six points $P_{ij}$ are pairwise distinct. For each three indices $i < j < k$ the points $P_{ij}$, $P_{ik}$, $P_{jk}$ are the vertices of a nondegenerate triangle; let $\Gamma_{ijk}$ be its circumcircle. Then the four circles $\Gamma_{123}$, $\Gamma_{124}$, $\Gamma_{134}$ and $\Gamma_{234}$ pass through exactly one common point, the *Miquel point* of the four lines.

## Remarks

Four distinct lines have six pairwise distinct intersection points exactly when no two of them are parallel and no three pass through a common point; such lines are in general position, and with their six points of intersection they form a complete quadrilateral (Johnson, §89, p. 61, and §196). $P_{ij}$ is then the intersection point of $\ell_i$ and $\ell_j$.

## Proof sketch

Apply Miquel's theorem to the triangle $P_{12} P_{13} P_{23}$ of the lines $\ell_1, \ell_2, \ell_3$, cut by $\ell_4$ at $P_{14}$, $P_{24}$, $P_{34}$: the circles $\Gamma_{124}$, $\Gamma_{134}$, $\Gamma_{234}$ have a common point. Apply it again to the triangle of $\ell_1, \ell_2, \ell_4$, cut by $\ell_3$: $\Gamma_{123}$, $\Gamma_{134}$, $\Gamma_{234}$ have a common point. Neither common point is $P_{34}$, since $P_{34}$, $P_{14}$, $P_{24}$ lie on $\ell_4$ and $P_{34}$, $P_{13}$, $P_{23}$ on $\ell_3$, and a circle meets a line in at most two points; so both are the second common point of $\Gamma_{134}$ and $\Gamma_{234}$, which meet at $P_{34}$ and in at most one other point.

## Related results

Let $A, B, C, D$ be pairwise distinct points, no three collinear, with $AB \nparallel CD$ and $AD \nparallel BC$, so that the four side lines $AB$, $BC$, $CD$, $DA$ have no two parallel and no three concurrent, and let $Q = AB \cap CD$ and $R = AD \cap BC$. The Miquel point of the four side lines is the center of the spiral similarity carrying $A$ to $B$ and $D$ to $C$, and of the one carrying $A$ to $D$ and $B$ to $C$ (Zhao, Section 4, Fact 7, via the [center of a spiral similarity](../../../euclidean-geometry/circles-and-conics/similarity-and-homothety/spiral-similarity-center.md)), and it lies on the line $QR$ if and only if $ABCD$ is cyclic (Zhao, Section 3, Fact 3, by angles in the same segment).

## Sources

- Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf>, Section 3, Facts 2 and 3, and Section 4, Fact 7.
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §89, p. 61 (a complete quadrilateral is the figure composed of four lines in general position and their six points of intersection) and §196, p. 139 (the circumscribed circles of the four triangles formed by four lines in general position are concurrent, from Miquel's theorem).
- *Miquel's theorem*, Wikipedia, https://en.wikipedia.org/wiki/Miquel%27s_theorem, section "Miquel and Steiner's quadrilateral theorem".
