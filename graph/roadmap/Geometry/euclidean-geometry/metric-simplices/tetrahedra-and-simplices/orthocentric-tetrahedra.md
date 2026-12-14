# Orthocentric tetrahedra

Let $V$ be a real inner product space and $P$ a Euclidean affine space over $V$ (a metric space that is a normed additive torsor over $V$), and let $A_0, A_1, A_2, A_3 \in P$ be affinely independent, the vertices of a tetrahedron. The tetrahedron is *orthocentric* when each of its three pairs of opposite edges is orthogonal:

$$\langle A_1 - A_0, A_3 - A_2 \rangle = \langle A_2 - A_0, A_3 - A_1 \rangle = \langle A_3 - A_0, A_2 - A_1 \rangle = 0.$$

Then the tetrahedron is orthocentric if and only if $\langle A_1 - A_0, A_3 - A_2 \rangle = 0$ and $\langle A_2 - A_0, A_3 - A_1 \rangle = 0$: two orthogonal pairs of opposite edges force the third.

## Remarks

In the sources the tetrahedron lies in Euclidean 3-space, and it is called orthocentric when its four altitudes, the lines through each vertex perpendicular to the plane of the opposite face, pass through one point; this holds exactly when its three pairs of opposite edges are orthogonal (Edmonds–Hajja–Martini, §1.1 and §2; Havlicek–Weiß, Theorems 2 and 3).

A tetrahedron is orthocentric if and only if the three sums of the squares of its opposite edges agree, $A_0A_1^2 + A_2A_3^2 = A_0A_2^2 + A_1A_3^2 = A_0A_3^2 + A_1A_2^2$: see [Orthocentric tetrahedra and sums of squared opposite edges](squared-opposite-edges-of-an-orthocentric-tetrahedron.md).

The four altitudes of an orthocentric tetrahedron pass through the point $2G - O$, the reflection of its circumcenter $O$ in its centroid $G$: see [Altitudes of an orthocentric tetrahedron](altitudes-of-an-orthocentric-tetrahedron.md).

## Proof sketch

For any four points, $\langle A_1 - A_0, A_3 - A_2 \rangle + \langle A_2 - A_0, A_1 - A_3 \rangle + \langle A_3 - A_0, A_2 - A_1 \rangle = 0$ (Havlicek–Weiß, identity (5)), so if the first two inner products vanish, so does the third.

## Sources

- A. L. Edmonds, M. Hajja and H. Martini, [*Orthocentric simplices and their centers*](https://arxiv.org/abs/math/0508080v1), *Results in Mathematics* 47 (2005), 266–295, §1.1 (orthocentric simplices, whose altitudes are concurrent), §2 (each edge of an orthocentric simplex is perpendicular to the opposite $(d-2)$-face, and a simplex with that property is orthocentric) and Theorem 3.1(a) (the dot-product characterization).
- H. Havlicek and G. Weiß, *Altitudes of a tetrahedron and traceless quadratic forms*, *American Mathematical Monthly* 110 (2003), 679–693, [authors' preprint](https://www.geometrie.tuwien.ac.at/havlicek/pub/hoehen.pdf): identity (5), Theorem 2 (two altitudes meet exactly when the corresponding opposite edges are orthogonal) and Theorem 3 (if one altitude meets two others, all four are concurrent). Locators are to the linked preprint.
