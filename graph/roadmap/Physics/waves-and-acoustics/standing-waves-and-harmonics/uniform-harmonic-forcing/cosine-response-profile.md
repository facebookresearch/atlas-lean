# Cosine response profile of a uniformly driven string

For the fixed string of length $L>0$ and wave speed $a>0$ under the uniform drive $F_0\cos(\omega t)$, let $k=\omega/a$ with $\omega>0$. For a profile continuous on $[0,L]$ and twice differentiable on $(0,L)$, a response $y_p(x,t)=X(x)\cos(\omega t)$ satisfies the spatial boundary-value problem

$$a^2X''+\omega^2X=-F_0,\qquad X(0)=X(L)=0.$$

The spatial equation and left endpoint give, for a real constant $B$, the profile

$$X(x)=\frac{F_0}{\omega^2}\bigl(\cos(kx)-1\bigr)+B\sin(kx).$$

The remaining endpoint condition is

$$B\sin(kL)=\frac{F_0}{\omega^2}\bigl(1-\cos(kL)\bigr).$$

If $\sin(kL)\ne0$, taking $B=F_0(1-\cos(kL))/(\omega^2\sin(kL))$ yields a particular solution with both ends fixed.

## Depends on

- [Fixed string under a spatially uniform cosine force](uniformly-driven-string.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes differentiate the profile in its spatial variable.

## Proof depends on

- [For m, k > 0, A cos(ωt) solves the oscillator with energy k A² / 2](../../../classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/oscillator-explicit-solution.md): at fixed $x$, the second time derivative of the trial response is $-\omega^2X(x)\cos(\omega t)$.
- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md): after shifting the constant particular solution, match the homogeneous profile and its first derivative at an interior point.
- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness for the first-order system of the profile and its derivative identifies it with that modal solution on the string interval, without assuming the given profile solves an ODE outside the string.
- [For μ > 0, the modal response is an oscillation at √μ](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): the spatial sine and cosine are added to the constant particular term $-F_0/\omega^2$ before applying the endpoints.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.1, equation (5.7), p. 286; on p. 287, the spatial equation, its general solution, the endpoint equations and coefficient (5.9).
