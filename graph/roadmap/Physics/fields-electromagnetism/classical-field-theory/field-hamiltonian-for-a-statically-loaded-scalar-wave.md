# Field Hamiltonian for a statically loaded scalar wave

Let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary. Consider a real scalar field $u$ and coefficients smooth up to the boundary, with Lagrangian

$$\mathcal L[u,u_t]=\int_\Omega\left(\tfrac12\rho u_t^2-\tfrac12 K|\nabla u|^2+fu\right)dx,$$

where $\rho>0$ is the density, $K$ the stiffness and $f$ the applied force density. Its canonical momentum density is $\pi=\rho u_t$, and the field Hamiltonian evaluated on the motion is

$$\mathcal H=\int_\Omega\left(\tfrac12\rho u_t^2+\tfrac12 K|\nabla u|^2-fu\right)dx.$$

Let $I$ be an open time interval. Assume $\rho,K,f$ are independent of time and $u$ is smooth up to the boundary and stationary under variations compactly supported in $\Omega\times I$. Write $P(t)=\int_{\partial\Omega}K u_t\,\partial_\nu u\,dS$, with $\nu$ the outward unit normal and $dS$ surface measure. If $P(t)=0$ for each $t\in I$, then $\mathcal H$ is constant on $I$. Fixed boundary displacement or a homogeneous Neumann condition gives zero boundary power.

## Depends on

- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md)
- [First variation and Euler–Lagrange equations on jet bundles](../../relativity-and-mathematical-physics/lagrangian-field-theory-on-jet-bundles/lagrangian-density-and-euler-lagrange-field-equations.md): specifies stationarity under compactly supported variations.
- [Legendre transform and hyperregular Lagrangians](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/legendre-transform-and-hyperregular-lagrangian.md): at fixed spatial position and fixed field and gradient, the scalar velocity derivative gives the momentum. This is the pointwise Legendre transform; the finite-dimensional page is not a theorem about an infinite-dimensional phase space.
- [Continuous derivatives up to the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): take the field and coefficients smooth enough that the bulk integrals and their boundary traces exist classically.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on a bounded domain and compact time subinterval the smooth differentiated density has an integrable bound.
- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): in the energy check, use the test function $K u_t$. The product rule for $K$ combines the bulk terms into $u_t\,\mathrm{div}(K\nabla u)$; it leaves boundary power $K u_t\partial_\nu u$, which vanishes for fixed displacement.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=331), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, (10.5.19)–(10.5.25) on pp. 320–321 and worked Example 10.5.3, (10.5.26), (10.5.28)–(10.5.29) and the conservation sentence, p. 321. The boundary qualification is the zero-net-power condition for conservation on a spatial domain.
