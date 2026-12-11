# Testing acceleration in the tangent plane

Equip a smooth embedded surface $S\subset\mathbb R^3$ with the Euclidean inner product on each tangent plane. The derivative of a tangent vector field along a curve need not itself be tangent: even a particle travelling freely on $S$ may accelerate in the ambient space. The test for free motion uses the tangent part, with the clock included in the data of the path.

## Expansion

- Write $P_p$ for orthogonal projection to $T_pS$. For a differentiable tangent field $Y$ along a smooth path $c$, the induced covariant derivative is $D_tY=P_{c(t)}Y'$. Indeed projection preserves the product rule for the tangent inner product; projecting ambient derivatives of two surface fields also preserves their bracket in the torsion identity. Thus it gives the metric, torsion-free connection.
- An affinely parametrised $C^2$ curve on an interval is geodesic exactly when $P_c c''=0$. This condition is pointwise and makes no assumption about extending the interval or choosing a global unit normal.
- In a regular defining equation $F=0$, a geodesic satisfies $c''=-D^2F(c)[c',c']\,\nabla F(c)/|\nabla F(c)|^2$. Differentiating $F(c)=0$ twice determines the normal component of acceleration for *every* surface curve; on a geodesic it determines the entire vector.
- The speed on a connected geodesic interval is constant, since $(|c'|^2)'=2\langle c'',c'\rangle=0$. Zero speed at one time gives the constant path; there is no need to divide by speed.
- For a $C^2$ change of clock $t=h(s)$ on a geodesic, the new tangential acceleration is $h''(s)c'(h(s))$. Exactly the affine clocks preserve the equation on a nonconstant geodesic; a constant path satisfies it for every clock.

## Depends on

- [Regular local defining equations](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [The metric, torsion-free connection](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Pointwise covariant differentiation along a curve](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.2.2 and §§2.2.4–2.3, pp. 90–97, and Theorem 2.27, p. 99 (symmetry and metric compatibility of the projected connection); §2.4.1, equations (2.37)–(2.39), p. 104 (projected derivative and decomposition of acceleration).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §8, Theorem 8.16 and Lemma 8.19, pp. 346–350 (equivalent local tests and affine speed).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15A, Lemma 15.2, p. 123. See also J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §16.1, Definition 16.4 and discussion, pp. 443–445.
