# Recognising a sheet in a subset of space

A subset of three-space is a smooth embedded surface near a point precisely when it is locally a smooth graph in suitable Cartesian coordinates, or equivalently the image of a rank-two chart filling a neighbourhood in the subspace topology. Full rank alone describes only a branch; it does not exclude a second sheet accumulating there.

## Expansion

- A smooth map $X:U\to\mathbb R^3$ on an open plane set has rank two at a parameter exactly when some pair of its coordinate functions has nonsingular Jacobian there. This pair gives smooth coordinates on a small parameter disc and writes that branch as a graph.
- A subset is a smooth embedded surface near $p$ precisely when some ambient neighbourhood cuts out a smooth graph after permuting Cartesian axes; equivalently that neighbourhood cuts out the image of a rank-two chart with continuous inverse. The projection from a graph gives the inverse explicitly.
- The same local test can use a smooth equation $h=c$ with $\nabla h(p)\ne0$: solve for a coordinate with nonzero partial derivative. Conversely, a graph $z=g(x,y)$ has defining equation $z-g(x,y)=0$. A regular level can be empty or disconnected; its nonempty connected components are surfaces in the connected-surface convention.
- An injective immersion need not pass the neighbourhood test. On $-\pi/2<t<\pi$ the ruled patch $(t,s)\mapsto(\sin t,\sin(2t),s)$ has rank two and is injective, but points with $t\to\pi$ accumulate on the line $t=0$ from a different tangent direction. The image is not an embedded surface there.
- For an embedded surface with its subspace topology, properness of the inclusion (compact sets have compact inverse images) is equivalent to closedness of the image in space. An entire smooth graph is proper, while an open disc in a plane is not. For a connected surface without boundary, compactness is stronger than properness: a plane is proper and noncompact.

Derived here, not stated by the cited sources: a surface can be an almost undistorted copy of a plane and still have no graph coordinate. Fix any $L>1$ and $0<a<L-1$. In the complex plane set $T(0)=0$ and $T(z)=e^{ia\log |z|}z$ for $z\ne0$. The radius is unchanged; changing $a$ to $-a$ gives the inverse. For $|z|=r\ge s=|w|>0$, compare the two points first at the same rotation angle, then rotate the shorter vector. Since a unit-circle chord is no longer than its arc,

$$|T(z)-T(w)|\le |z-w|+as\log(r/s)\le(1+a)|z-w|.$$

Here $s\log(r/s)\le r-s\le |z-w|$; a zero argument gives equality of distances. The inverse has the same bound. Thus $(z,h)\mapsto(T(z),h)$ is an ambient $L$-bi-Lipschitz homeomorphism of Euclidean three-space.

The image of the vertical plane $\mathbb R\times\mathbb R$ is $T(\mathbb R)\times\mathbb R$. A graph over any linear plane would project injectively near the origin along some line. A vertical line through zero lies in the surface. For a nonvertical line of direction $(u,b)$, $u\ne0$, choose positive radii $r_j\downarrow0$ with $a\log r_j=\arg u-2\pi j$. Then $(T(r_j),r_j b/|u|)=r_j(u,b)/|u|$ is on both the line and the surface. Every such projection therefore identifies the origin with arbitrarily close, distinct points. The obstruction is not a returning second sheet: the entire surface is the image of one plane by a global homeomorphism. The smooth graph test uses a nonsingular derivative, not just small metric distortion.

## Depends on

- [Local defining function](../curvature-of-hypersurfaces/is-local-defining-function.md)
- [Injective differential gives an immersion](../../../differentiable-manifolds/differential-topology/immersions/immersion-at-of-injective-mfderiv.md)
- [Regular level sets are locally graphs](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [Regular level sets are locally parametrized by immersions](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-parametrization.md)

## Proof depends on

- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§8A–F, pp. 76–79, especially Exercise 8.5](https://arxiv.org/pdf/2012.11814v7#page=76).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§1.1.3, Theorem 1.10, pp. 6–8](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=14).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [§2.2, Theorem 2.5, pp. 11–12](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=11).
- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§§6.1–2, pp. 75–85](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=81).
- F. Paulin, *Introduction topologique à la géométrie*, Université Paris-Saclay, M1, 2025–2026, [p. 135, Theorem 4.5](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=135) and [p. 138, remark (2)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=138), for the graph criterion and a topological submanifold of the plane that is not locally the graph of a continuous function.
