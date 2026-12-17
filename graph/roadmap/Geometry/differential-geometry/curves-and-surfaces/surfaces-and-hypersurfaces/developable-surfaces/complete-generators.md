# Complete parallel lines on a proper flat surface

A cylindrical surface need not be round. Its defining property here is invariance under every translation along one fixed nonzero vector. A connected, properly embedded, smooth noncompact flat surface without boundary has such a direction globally, even at points where the normal has zero differential. No straight axis or parametrisation of the plane is assumed.

## Expansion

- For a unit vector $e$ and an arbitrary set $M\subset\mathbb R^3$, establish the equivalence between containing $p+\mathbb R e$ for every $p\in M$ and the identity $M=\{q+te:q\in M\cap e^\perp,\ t\in\mathbb R\}$. Each such line meets $e^\perp$ exactly once.
- Let $M$ be nonempty, connected, smooth, embedded, noncompact, without boundary, closed in $\mathbb R^3$, and of zero Gauss curvature. Show that a ruling through a point where the shape operator has rank one extends to a whole line of rank-one points. Use the [affine reciprocal-curvature law](affine-reciprocal-curvature.md) in arclength along the maximal ruling to exclude curvature tending to zero at a finite endpoint. Use [geodesic completeness](closed-surface-geodesic-completeness.md) to exclude finite-time escape, then use the smooth kernel line field at the rank-one endpoint to continue the same straight curve.
- Under the same hypotheses, obtain one unit vector $e$ with $p+\mathbb R e\subset M$ for every $p\in M$, including both boundary and interior points of the rank-zero set. When a rank-one point exists, justify completeness for the flat-cover theorem and identify the universal Riemannian cover with the Euclidean plane. Lift the complete unit-speed ruling to a whole straight line via the covering local isometry. The covering followed by the embedding must preserve path lengths and map the lifted line isometrically onto the ruling. Apply the two-anchor chord comparison to this map without assuming it is injective. When the shape operator vanishes everywhere, show that the tangent planes have constant direction and use connectedness and properness to obtain an entire affine plane. An arbitrary open patch of a flat cone need not contain any complete line.
- For such a direction $e$, show that $M\cap e^\perp$ is a properly embedded smooth plane curve without boundary by checking that height along $e$ has derivative one on the tangent vector $e$. Show that translation is a diffeomorphism from the section times $\mathbb R$ onto $M$, with inverse given by orthogonal projection and height. Account for the circular section, which gives a surface not diffeomorphic to the plane.

## Depends on

- [Straight segments and a test for flatness](ruled-patches.md)

## Proof depends on


- [Straight coordinates on a rank-one patch](straight-coordinates-on-a-rank-one-patch.md) (the two smooth principal line fields have distinct eigenvalues here; taking local first integrals of the transverse fields gives the required coordinates)
- [Bending the plane with one axis kept straight](straight-axis.md) (the chord estimates need preservation of path lengths, not injectivity)
- [The implicit function theorem for taking a transverse section](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Reciprocal curvature is affine along a rank-one ruling](affine-reciprocal-curvature.md)
- [Geodesic completeness of closed embedded surfaces](closed-surface-geodesic-completeness.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=97), v7, §§8A–D, pp. 76–78 (embedded, proper and open surfaces); §10D, the theorem following Exercise 10.12, p. 97; §10B, p. 93 and Exercise 9.7, p. 84 (principal coordinates for distinct eigenvalues). The theorem is stated there with indications, not proved by the local chart calculation alone.
- M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, revised second edition, Dover, 2016, §5-3, Proposition 5, p. 337 (closed embedded surfaces are complete); §5-8, pp. 414–421, especially Propositions 2–3 and the proof of the theorem. The proof controls the limiting rulings at the boundary of the rank-one locus and deals separately with open planar regions; it does not assume a global plane chart.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=213), 12 January 2011, §4.5, Theorem 4.57(ii), p. 203 (the complete simply connected flat cover is Euclidean), and Exercise 4.65(ii), p. 205 (cylinder over a plane curve).
