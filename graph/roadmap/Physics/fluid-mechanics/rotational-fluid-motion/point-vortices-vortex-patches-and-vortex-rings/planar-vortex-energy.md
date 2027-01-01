# Planar vortex energy functional

Let an incompressible liquid of constant density $\rho>0$ fill the plane. Let its continuous, piecewise smooth velocity vanish at infinity and have stream function $\psi$, so that $(u,v)=(-\partial_y\psi,\partial_x\psi)$. Here piecewise smooth means smooth up to the interfaces from either side, with locally finitely many smooth pieces. Suppose the bounded vorticity $\zeta$ agrees with $\partial_x v-\partial_y u$ almost everywhere, vanishes outside a bounded region and satisfies $\int_{\mathbb R^2}\zeta\,dx\,dy=0$.

The kinetic energy $T$ for a unit depth satisfies

$$
T=\frac{\rho}{2}\int_{\mathbb R^2}(u^2+v^2)\,dx\,dy
=-\frac{\rho}{2}\int_{\mathbb R^2}\psi\,\zeta\,dx\,dy.
$$

## Depends on

- [Euclidean Curl](../euclidean-curl.md)

## Proof depends on

- [Poisson equation for a compactly supported volume source](../../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/poisson-equation-for-a-compactly-supported-volume-source.md) for the mollified vorticity with reversed sign.
- [Liouville's theorem for bounded harmonic functions](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/liouville-theorem-for-bounded-harmonic-functions.md) for the gradient of the harmonic difference.
- [Gauss divergence theorem (item 1)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) on the smooth pieces.
- [Local smooth approximation of Sobolev functions by mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md) for $\psi$ on bounded disks, with two weak derivatives in $L^1$.
- [Local integrability of the Newtonian and logarithmic kernels](../../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/local-integrability-of-the-newtonian-and-logarithmic-kernels.md) for the planar stream function.
- [Green's first identity](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. I, Art. 10, (3), p. 8; Ch. VII, Art. 146, discussion following (1), p. 204; Art. 154, (3)–(7), p. 219; Art. 157, assumption before (1) and formula (3), p. 229.
