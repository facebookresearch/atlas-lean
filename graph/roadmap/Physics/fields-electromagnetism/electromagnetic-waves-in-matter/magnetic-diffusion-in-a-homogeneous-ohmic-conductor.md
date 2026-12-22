# Magnetic diffusion in a homogeneous Ohmic conductor

Consider a charge-free homogeneous isotropic conductor in an open region of $\mathbb R^3$, with constant permeability $\mu>0$ and conductivity $\sigma>0$. Let $E$ and $B$ be smooth electric and magnetic induction fields there on a time interval. Assume Ohm’s law $J=\sigma E$. In the slowly varying model, omit the displacement current from Ampère’s law, so that the equations used are

$$\nabla\times B=\mu\sigma E,\qquad \partial_t B=-\nabla\times E,\qquad \nabla\cdot B=0.$$

Then the magnetic induction satisfies the diffusion equation

$$\partial_t B=\frac{1}{\mu\sigma}\,\Delta B,$$

where $\Delta$ acts on each spatial component. This is an implication of the reduced equations, not an exact reduction of the full Maxwell system with displacement current retained.

## Depends on

- [Divergence from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Curl from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md): write $B=\mu H$ for the constant-permeability medium. The full Ampère equation on the linked page includes a displacement current; here it is explicitly omitted.
- [Local Ohm law for the current density](../electromagnetic-fields-and-waves/ohm-s-law-for-a-uniform-conductor/ohm-current-density.md): the linked law is the scalar component relation. Isotropy gives the same conductivity in each Cartesian component, so $J=\sigma E$.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): take the ordinary positive-second-derivative convention $\Delta=\partial_1^2+\partial_2^2+\partial_3^2$ on each field component.

## Proof depends on

- [Curl from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md): substitute $E=(\mu\sigma)^{-1}\nabla\times B$ into Faraday’s law. The two curls carry an overall minus sign. Expanding their $i$th component and commuting mixed spatial derivatives gives $[\nabla\times(\nabla\times B)]_i=\partial_i\sum_j\partial_j B_j-\sum_j\partial_j^2 B_i$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): at fixed time the spatial components of $B$ are smooth, so their second derivatives can be reordered in the double-curl expansion.
- [Divergence from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md): the divergence constraint kills the first term, leaving the positive coefficient of the Laplacian in the diffusion equation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=408), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §14.2.3, (14.2.7), p. 398, with Gauss, Faraday and Ampère laws (14.2.2)–(14.2.4), p. 397. The derivation replaces the displacement-current equation by the conducting approximation before taking the second curl.
- For symmetry of second derivatives of smooth components see [pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean#L538-L543). Pinned Physlib also gives the [double-curl identity for a twice continuously differentiable spatial vector field](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/SpaceAndTime/Space/Derivatives/Curl.lean#L241-L253).

## Related topics

- [Source-free fields in a homogeneous medium obey the wave or telegraph equation](../electromagnetic-radiation-foundations/wave-and-telegraph-equations-in-a-homogeneous-medium.md): retaining displacement current gives a second time derivative as well as an Ohmic damping term. That is a different system.
