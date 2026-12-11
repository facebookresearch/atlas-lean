# Brocard's theorem

Let $A, B, C, D$ be pairwise distinct points of a circle $\omega$ with center $O$ in the Euclidean plane such that $AB \nparallel CD$, $AC \nparallel BD$ and $AD \nparallel BC$. Let $P$ be the intersection of $AC$ and $BD$, $Q$ that of $AB$ and $CD$, and $R$ that of $AD$ and $BC$. Then

$$\langle P - O, Q - R \rangle = \langle Q - O, R - P \rangle = \langle R - O, P - Q \rangle = 0,$$

so $O$ is the orthocenter of the triangle $PQR$. Moreover each of $P, Q, R$ is the pole, with respect to $\omega$, of the line through the other two: the triangle $PQR$ is self-polar.

The four points may lie on $\omega$ in any order; the three diagonal points $P, Q, R$ are pairwise distinct, not collinear, and different from $O$. Polars are Mathlib's [`EuclideanGeometry.Sphere.polar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/PolePolar.lean#L50 "EuclideanGeometry.Sphere.polar"), with La Hire's reciprocity [`EuclideanGeometry.Sphere.mem_polar_iff_mem_polar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/PolePolar.lean#L123 "EuclideanGeometry.Sphere.mem_polar_iff_mem_polar").

Proof sketch (Zhao, Facts 8 and 10–15): let $M$ be the Miquel point of the lines $AB$, $BC$, $CD$, $DA$. As $ABCD$ is cyclic, $M$ lies on $QR$ (Fact 3), and the spiral similarities centered at $M$ give $OM \perp QR$ (Fact 8). When neither $AC$ nor $BD$ is a diameter, $A, O, C, M$ and $B, O, D, M$ are concyclic (Fact 10), and $AC$, $BD$, $OM$ are the three radical axes of $\omega$ and these two circles, so $P$ lies on $OM$ (Fact 11). Hence $OP \perp QR$, and $M$ is the inverse of $P$ in $\omega$ (Fact 12), so $QR$ is the polar of $P$ (Fact 13); relabeling the four points gives the other two polars and perpendicularities. With $r$ the radius of $\omega$, a point $X$ lies on the polar of $P$ exactly when $\langle X - O, P - O \rangle = r^2$. The three inner products and these polar conditions are continuous functions of $A, B, C, D$ on the open set of admissible configurations, in which those with neither $AC$ nor $BD$ a diameter are dense, so they hold also when $AC$ or $BD$ is a diameter.

## Depends on

None among the pages; the statement uses only a circle, lines and inner products; polars are Mathlib's definition.

## Proof depends on

- [Miquel point of four lines](../complete-quadrilaterals/miquel-point-four-lines.md): the point $M$ of the proof sketch.
- [Radical center theorem](../../../euclidean-geometry/circles-and-conics/radical-axes-and-coaxal-circles/radical-center-theorem.md): the lines $AC$, $BD$ and $OM$ concur.
- [Center of a spiral similarity](../../../euclidean-geometry/circles-and-conics/similarity-and-homothety/spiral-similarity-center.md): the spiral similarities centered at $M$ behind $OM \perp QR$.

## Sources

- *Brokard's theorem*, Wikipedia, https://en.wikipedia.org/wiki/Brocard%27s_theorem, section "Statement".
- Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf>, Sections 4–8, Facts 8–15 and the summary theorem.
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §143, pp. 105–106 (the diagonal points of a complete quadrangle inscribed in a circle are the vertices of a self-conjugate triangle, and the altitudes of a self-conjugate triangle pass through the center).
