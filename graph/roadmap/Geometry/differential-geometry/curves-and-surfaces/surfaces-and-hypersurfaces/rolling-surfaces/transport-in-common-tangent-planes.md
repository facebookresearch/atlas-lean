# Transport in common tangent planes

Let $x_i:[a,b]\to S_i$ be smooth curves on smooth oriented surfaces in $\mathbb R^3$ with Gauss maps $n_i$. Suppose their normals agree at corresponding times: $n_1(x_1(t))=n_2(x_2(t))$ for every $t\in[a,b]$. Identify the tangent planes by translation. The parallel transports along the two curves are identical under these identifications.

In the common linear plane $E(t)$ the test for a smooth field $v(t)\in E(t)$ to be parallel on either curve is $v'(t)\perp E(t)$.

## Depends on

- [Tangent plane of a smooth embedded surface](../tangent-plane-of-an-embedded-surface.md)
- [Parallel tangent field along a surface path](../turning-and-parallel-transport/parallel-tangent-field.md)
- [Parallel transport along a smooth surface curve](../turning-and-parallel-transport/parallel-transport.md)
- [Orienting a smooth surface in three-space](../orientation-of-an-embedded-surface.md)

## Proof depends on

- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [The convex projection is $1$-Lipschitz](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [Taylor remainder for a map with Lipschitz derivative](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/newton-s-method-for-minimization/norm-sub-sub-le-of-lipschitz-fderiv.md)
- [The connection and a parallel transverse field at the waist](../embedded-surface-geodesics/tangent-acceleration.md)
- [Geodesic velocity condition](../../../differentiable-manifolds/riemannian-geometry/geodesic-flow/is-geodesic-velocity-curve.md)
- [Normal sphere and tangent hyperplane](../curvature-of-hypersurfaces/normal-derivative.md)
- [The tangent space of the sphere is an orthogonal complement](../../../differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/sphere-tangent-space-orthogonal-complement.md)

## Expansion

- Formulate the comparison for smooth paths with equal translated tangent planes at all times, without fixing matching normals. Compare the transports of equal initial vectors at each time. Do not assume just endpoint agreement or use a differential between surfaces.
- For a smooth unit normal $n(t)$ along $x(t)$ compare transport along $x$ with transport along $n$ on the round sphere, using $T_{x(t)}S=n(t)^\perp=T_{n(t)}S^2$. Include stops and retraced arcs without inverting the Gauss differential. Compare the return maps when both paths close, and test whether they must be identities.
- For a smooth path and partitions $a=t_0<\cdots<t_k=b$ of mesh $\delta$, justify convergence of $P_{t_k}\cdots P_{t_1}$ on $E(a)$ to transport, with $P_t$ the orthogonal projection onto $E(t)$. For a smooth parallel field $V$ seek a uniform $O((t-s)^2)$ bound on $\|P_tV(s)-V(t)\|$ and a total bound $O((b-a)\delta)$ using contraction.
- Compare $X(u,h)=((1+h^2)\cos u,\sin u,h)$ with the round cylinder $x^2+y^2=1$ at $h=0$. Use the waist connection calculation to compare the planes and track the coefficients of $U=(-\sin u,\cos u,0)$ and $H=(0,0,1)$. Check the unit-speed geodesic and parallel height field, and distinguish the waist agreement from rotational symmetry about the cylinder axis.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §§16A–B, Proposition-Definition 16.2 and Observation 16.3 with its preceding tangent-plane argument, pp. 134–135.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), lecture notes dated 12 January 2011, §3.1, Definition 3.1 and Theorem 3.3, pp. 134–136, for the field equation and uniqueness along smooth paths.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, PDF dated 23 April 2026, §8.2, p. 320, equality of translated tangent spaces immediately before Proposition 8.8.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Observation 16.3, p. 135, and §17D, p. 144, for comparison with the spherical normal image; Exercise 16.5, p. 137, and hint, p. 202, for a nonidentity return on the sphere.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §16C, pp. 136–137, for the projection interpretation, not a quantitative error estimate.
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2 AAG, 2026–27, PDF dated 10 December 2026, Exercise E.70, p. 362, and solution, pp. 372–373, for the deformed surface and covariant derivatives at the waist.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), lecture notes dated 12 January 2011, §3.1, Theorem 3.4(i), p. 136, for linearity of transport.
