# Finite-degree spaces for orbital angular momentum

Let $\mathcal D_k=\{P(x)e^{-|x|^2/2}:\deg P\le k\}$ for a nonnegative integer $k$, where $\deg$ is total degree. Each orbital component $L_j$ preserves this finite-dimensional space. In particular $L^2$ and $L_3$ both act on $\mathcal D_k$, so their joint eigenvalue equations there are finite matrix equations.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)
- [Invariant subspace of a linear operator](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md)
- [Restriction to an invariant subspace](../../../LinearAlgebra/linear-maps-and-duality/restriction-to-an-invariant-subspace.md)

## Proof depends on

- [Cartesian Shell card](../../../Chemistry/quantum-chemistry-and-spectroscopy/gaussian-basis-sets/cartesian-shell-card.md): there are only finitely many three-variable monomials at each degree from zero through $k$.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): apply the real rule to the real and imaginary polynomial parts times the real Gaussian.
- [Total Degree pderiv lt](../../../Algebra/not-yet-classified/pderiv-aeval/total-degree-pderiv-lt.md): a nonzero polynomial partial derivative lowers total degree by at least one, so multiplication by one coordinate does not exceed the original bound.

## Expansion

Attach the cancellation of the derivatives of the radial Gaussian in the antisymmetric coordinate formula (8.18), leaving the degree bound in (8.23) unchanged, p. 210.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), AMS Graduate Studies in Mathematics 157, §8.2, p. 210, (8.18) and assertion after (8.23); p. 211, first paragraph following (8.24).
