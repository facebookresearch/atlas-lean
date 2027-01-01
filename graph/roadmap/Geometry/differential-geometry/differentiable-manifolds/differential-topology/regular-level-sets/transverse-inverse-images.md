# Transverse inverse images and the boundary restriction

On the closed upper half-plane, the two coordinate functions have surjective differentials everywhere. Yet their zero fibres look different: the fibre of the horizontal coordinate is a ray with an endpoint, while the fibre of the height is a whole line with no endpoints. The distinction is visible in the derivative **along the boundary**. The first coordinate varies there; the second is constant.

Let $f:M\to N$ be a fixed smooth map of finite-dimensional, Hausdorff, second-countable real manifolds, of dimensions $m$ and $n$. The target $N$ and its embedded submanifold $S$ are without boundary. Initially $M$ is also boundaryless. Write $W=f^{-1}(S)$ and let $c$ be the codimension of $S$. Only the directions normal to $S$ need to be reached: for example, the horizontal line parametrised by $t\mapsto(t,0)$ meets the vertical axis transversely in the plane, although its derivative never surjects onto the plane.

At each $x\in W$, put $y=f(x)$. Transversality means $df_x(T_xM)+T_yS=T_yN$, not necessarily a direct sum. In a chart flattening $S$, let $p$ be the projection to its $c$ normal coordinates, with $S$ given locally by $p=0$.

For transverse $f$ and $x\in W$, the kernel of $d(p\circ f)_x$ is $T_xW=(df_x)^{-1}(T_yS)$. This identifies [normal directions at the point](normal-quotient-isomorphism.md) without choosing a metric.

**A source with ordinary smooth boundary.** Test $f$ on the full tangent space at every incidence and also test $f|_{\partial M}$ at each incidence on the boundary: $df_x(T_x\partial M)+T_yS=T_yN$. Under these hypotheses a nonempty $W$ is an embedded manifold with boundary of dimension $m-c$, with the same tangent formula and with intrinsic boundary $\partial W=W\cap\partial M$.

## Depends on

- [Transversality to a submanifold](transversality-to-a-submanifold.md)
- [The differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)
- [Boundary of a manifold](../../smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Tangent hyperplane to the boundary](../../differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/boundary-tangent.md)

## Proof depends on

- [Testing transversality in normal coordinates](normal-coordinate-test.md)
- [A transverse inverse image and its tangent spaces without boundary](transverse-preimage-tangent-space.md)
- [Regular fibres at a smooth boundary](regular-fibres-with-boundary.md)

## Sources

- Marco Gualtieri, [*Topology I: smooth manifolds*, MAT1300F, Week 5](https://www.math.utoronto.ca/mgualt/courses/MAT1300F-2012/docs/1300-2012-notes-5.pdf#page=3), University of Toronto, 2012, Def. 3.4 and Props. 3.5, 3.8, pp. 23–24 (PDF pp. 3–4), with the inclusion of $S$ as second map; Prop. 2.22 and footnote 2, p. 21 (local half-space model).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=189), Orsay M1, 2025–26, Prop. 4.12(2), pp. 143–144, and Prop. 5.6, pp. 189–190 (the tangent kernel in local coordinates and the boundary cut for a point regular for both maps).
- Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2, 2026–27, Prop. 0.4, p. 12 (transverse inverse image in the boundaryless case).
- Eckhard Meinrenken, [*Lie Groupoids and Lie Algebroids*](https://www.math.utoronto.ca/mein/teaching/MAT1341_LieGroupoids/Groupoids.pdf#page=26), University of Toronto, Fall 2017, §4.8, Definition 4.17(b) and Remarks 4.18(c), pp. 26–27 (boundaryless tangent formula); §8.2, p. 47, (19) and the following sentence (normal spaces).
- Victor Guillemin and Alan Pollack, *Differential Topology*, Prentice-Hall, 1974, ch. 2, §1, theorem on p. 60 and proof on pp. 61–62 (not read; unverified).
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, Prop. 4.7, p. 91; Problem 8.15(a,b,d–f), pp. 266–267 (regular fibres, transverse intersections and their tangents; the problem gives hints).
- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, Thm. 1.10 and Def. 1.11, printed pp. 6–8 (PDF pp. 14–16), for local defining equations and the regular-value test.
- Tau Ceti Project, [*Tangential bordism*, §2.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/TangentialBordism/README.md#L761-L790): the ordinary-boundary inverse image and its pointwise normal directions are the fixed-map case of the neat inverse images used there.
