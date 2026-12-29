# Which of three half-line beam boundary conditions conserve energy?

For a real solution of $u_{tt}+Ku_{xxxx}=0$ on $x>0$, $K>0$, let

$$
E(t)=\frac12\int_0^\infty (u_t^2+Ku_{xx}^2)\,dx.
$$

Suppose $u$ is smooth up to $x=0$ and its derivatives decay rapidly at infinity, locally uniformly in time. Then $E^{\prime}(t)=K(u_tu_{xxx}-u_{xt}u_{xx})(0,t)$. A clamp $u=u_x=0$ for all $t$ conserves $E$. Neither $u=u_{xxx}=0$ nor $u_x=u_{xx}=0$ alone guarantees conservation: the first pair admits a finite-energy solution with $E^{\prime}(0)>0$, the second one with $E^{\prime}(0)<0$.

## Depends on

- [Beam Mode Energy](beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-energy.md)
- [Is Clamped Free](beam-modes-simply-supported-mode-and-clamped-fre/is-clamped-free.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Mode Family iterated Deriv four](beam-modes-simply-supported-mode-and-clamped-fre/mode-family-iterated-deriv-four.md)
- [Non-stationary phase estimate](../../../Analysis/distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md)

## Expansion

A good expansion links:

- a page defining the beam equation $u_{tt}+Ku_{xxxx}=0$ on the half-line $x>0$ and its energy $E$ (the linked mode-energy page works on an interval $[0,L]$)
- a page for the pointwise energy law $\partial_t\tfrac12(u_t^2+Ku_{xx}^2)=K\partial_x(u_{xt}u_{xx}-u_tu_{xxx})$ of this equation
- a page for differentiating a parameter integral under the integral sign by dominated convergence

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=100), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §2.7, Problem 2, printed p. 90, for the beam equation $u_{tt}+Ku_{xxxx}=0$ on the half-line, the energy $E$ and the three boundary pairs. Problem 2 gives the clamped conservation law as a proof exercise. It asks for conservation also under the other two boundary pairs, for which the finite-energy solutions on this page give counterexamples. Example 14.1.3, (14.1.16)–(14.1.17), printed p. 396, gives the local biharmonic wave energy law; in one spatial dimension, after rescaling time, it supplies the pointwise law integrated here.

The integrated half-line identity under the stated smoothness and decay assumptions, and the two finite-energy counterexamples for the unclamped pairs, are derived here.
