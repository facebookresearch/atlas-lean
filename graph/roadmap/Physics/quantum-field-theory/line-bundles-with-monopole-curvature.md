# A Hermitian line bundle with the curvature of a magnetic monopole

Let $e,g\in\mathbb R$ and $\hbar>0$. On $X=\mathbb R^3\setminus\{0\}$ take the [magnetic field of a monopole](north-and-south-monopole-potentials.md) $B=g\hat r/r^2$, where $r$ is the distance from the origin and $\hat r(x)=x/r$ the outward radial unit vector. Its outward flux through every sphere centred at the origin is $G=4\pi g$. Its flux two-form is

$$
(F_B)_x(u,v)=B(x)\cdot(u\times v)\qquad(x\in X,\ u,v\in\mathbb R^3).
$$

There is a smooth Hermitian line bundle $L\to X$ with a unitary connection $\nabla$ whose [curvature](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md) is

$$
F_\nabla=-\frac{ie}{\hbar}F_B
$$

if and only if $eG/\hbar\in2\pi\mathbb Z$, that is, $2eg/\hbar\in\mathbb Z$.

For every such $(L,\nabla)$ and every sphere $S$ centred at the origin, oriented by the outward normal,

$$
\frac{i}{2\pi}\int_S F_\nabla=\frac{2eg}{\hbar},
$$

and this number is the [first Chern number](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md) of the restriction of $L$ to $S$.

Here a connection is unitary if $d\langle s,t\rangle=\langle\nabla s,t\rangle+\langle s,\nabla t\rangle$ for all smooth local sections $s$ and $t$.

## Depends on

- [North and south potentials for a magnetic monopole](north-and-south-monopole-potentials.md), for the monopole field
- [Vector bundle with $C^n$ transition maps](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/vector-bundle-with-cn-transition-maps.md)
- [$C^n$ Riemannian metric on a vector bundle](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/cn-riemannian-metric-on-a-vector-bundle.md), for the real part of a Hermitian metric
- [Curvature two-form and Bianchi identity of a bundle connection](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)
- [Chern classes via Chern–Weil theory](../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md), for the first Chern number

## Proof depends on

- [North and south potentials for a magnetic monopole](north-and-south-monopole-potentials.md), for the connection forms on the two patches
- [Single-valued phase on the monopole overlap](single-valued-phase-on-the-monopole-overlap.md), for the transition function
- [Radial homotopy on a star-shaped open set](../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/radial-homotopy-on-a-star-shaped-open.md), for closed one-forms on the two patches
- [Exterior derivative on fixed vectors](../../Analysis/calculus-in-normed-spaces/exterior-derivative-on-fixed-vectors.md), for the exterior derivative of the one-form of a potential
- [Global existence and uniqueness for homogeneous linear ODEs](../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), for parallel transport along rays
- [Smooth dependence on initial data](../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md), for its smoothness in the end point, after the time and the end point are added as coordinates

## Expansion

A good expansion has pages for the steps of the proof:

- the line bundle obtained by gluing the trivial bundles over the domains of the north and south potentials with the transition function $\exp(2ieg\varphi/\hbar)$, and its connection;
- a line bundle with a unitary connection over a star-shaped open subset of $\mathbb R^3$ has a unit section in which the connection has any prescribed potential with the right curvature;
- comparison of two such sections on the overlap, which gives a smooth function $u\colon V\to U(1)$ with $u^{-1}du=i(2eg/\hbar)\,d\varphi$ and so the integrality.

Compare the sign and the normalization of the Chern number with the cited notes.

## Sources

- D. Tong, [*Gauge Theory*](https://www.damtp.cam.ac.uk/user/tong/gaugetheory/gt.pdf), University of Cambridge lecture notes (2018), §1.1.2, the Chern number discussion following (1.8), with $G=4\pi g$. The notes use the total flux as the magnetic charge. The equivalence for line bundles over $X$ is derived here.
- T. T. Wu and C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge fields*, Physical Review D 12 (1975), [3845–3857](https://doi.org/10.1103/PhysRevD.12.3845) (not read; unverified).
