# Complete parallel lines on a proper flat surface

A cylindrical surface need not be round. Its defining property here is invariance under every translation along one fixed nonzero vector. A connected, properly embedded, smooth noncompact flat surface without boundary has such a direction globally, even at points where the normal has zero differential. No straight axis or parametrisation of the plane is assumed.

## Expansion

- For a unit vector $e$ and a set $M\subset\mathbb R^3$, containing $p+\mathbb R e$ for every $p\in M$ is equivalent to $M=\{q+te:q\in M\cap e^\perp,\ t\in\mathbb R\}$. Each generator meets that perpendicular plane exactly once.
- Suppose $M$ is nonempty, connected, smooth, embedded, noncompact, without boundary, closed as a subset of $\mathbb R^3$, and $K=0$ everywhere. A ruling starting where the shape operator has rank one extends as a whole line of rank-one points. It cannot meet a point of rank zero at finite arclength: the reciprocal nonzero principal curvature is affine along the ruling, so the curvature cannot tend to zero at a finite endpoint. A finite endpoint on the surface must therefore still have rank one. There the smooth kernel line field continues the same straight integral curve; completeness rules out escape in finite arclength.
- Under the same hypotheses there exists a single unit vector $e$ such that $p+\mathbb R e\subset M$ for **every** $p\in M$. This includes points on the boundary and in the interior of the rank-zero set; extending one rank-one ruling does not by itself settle these cases. An arbitrary open piece of a flat cone need not contain any complete line.
- For such a direction the section $M\cap e^\perp$ is a properly embedded smooth plane curve without boundary: height along $e$ has derivative one on the tangent vector $e$. Translation gives a diffeomorphism from that section times $\mathbb R$ onto $M$, with inverse given by orthogonal projection and height. The section can be a circle, so the surface need not be diffeomorphic to the plane.

If there is a rank-one point, lift its complete unit-speed ruling to the Euclidean universal cover of the complete flat surface. The lift is a whole straight line because the covering is a local isometry. Compose the covering with the embedding: this map preserves path lengths and takes the lifted line isometrically onto the original line. The two-anchor chord comparison therefore supplies the same direction everywhere in its image, including open planar pieces, without assuming the covering is injective. If the shape operator is zero everywhere, the tangent planes have constant direction; connectedness and properness give an entire affine plane.

## Depends on

- [Straight segments and a test for flatness](ruled-patches.md)

## Proof depends on

- [Straight coordinates on a rank-one patch](straight-coordinates-on-a-rank-one-patch.md) (the two smooth principal line fields have distinct eigenvalues here; taking local first integrals of the transverse fields gives the required coordinates)
- [Bending the plane with one axis kept straight](straight-axis.md) (the chord estimates need preservation of path lengths, not injectivity)
- [The implicit function theorem for taking a transverse section](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=97), v7, §§8A–D, pp. 76–78 (embedded, proper and open surfaces); §10D, the theorem following Exercise 10.12, p. 97; §10B, p. 93 and Exercise 9.7, p. 84 (principal coordinates for distinct eigenvalues). The theorem is stated there with indications, not proved by the local chart calculation alone.
- M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, revised second edition, Dover, 2016, §5-3, Proposition 5, p. 337 (closed embedded surfaces are complete); §5-8, pp. 414–421, especially Propositions 2–3 and the proof of the theorem. The proof controls the limiting rulings at the boundary of the rank-one locus and deals separately with open planar regions; it does not assume a global plane chart.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=213), 12 January 2011, §4.5, Theorem 4.57(ii), p. 203 (the complete simply connected flat cover is Euclidean), and Exercise 4.65(ii), p. 205 (cylinder over a plane curve).
