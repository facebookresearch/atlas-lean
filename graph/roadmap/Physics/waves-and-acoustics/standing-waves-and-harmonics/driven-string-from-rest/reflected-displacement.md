# Reflected displacement of a driven unit string starting from rest

A string on $[0,1]$ with wave speed one has fixed ends, zero initial displacement and zero initial velocity. The spatially uniform drive is $\cos t$, so the forced wave equation is $y_{tt}=y_{xx}+\cos t$. Set

$$B=\frac{\cos 1-1}{\sin 1},\qquad X(x)=\cos x-B\sin x-1.$$

Let $F$ agree with $-X$ on $[0,1]$, reflect it oddly onto $(-1,0)$, and extend it with period $2$. Lebl’s displacement formula is

$$y(x,t)=X(x)\cos t+\frac{F(x+t)+F(x-t)}2,\qquad 0\le x\le1,\ t\ge0.$$

The first term is the drive-frequency particular solution; the reflected term cancels its initial displacement. This formula gives the fixed endpoint and initial values. The differential equation is read classically on the smooth pieces of the reflected profiles, without a global twice-differentiability assertion at their joins.

## Depends on

- [Odd periodic extension of fixed-end string data](../odd-periodic-extension-of-fixed-end-data.md)
- [Fixed-end string problem with prescribed displacement and velocity](../fixed-end-string-problem.md)
- [A real function of t and x as a one-component vector field](../../travelling-wave-solutions-of-the-wave-equation/scalar-wave-field.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Free-wave correction for a driven string starting from rest](free-wave-correction.md): use superposition where the profiles are twice differentiable; the initial displacement for the free wave is $-X$ and its initial velocity is zero.
- [For m, k > 0, A cos(ωt) solves the oscillator with energy k A² / 2](../../../classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/oscillator-explicit-solution.md): at fixed $x$, the second time derivative of $X(x)\cos t$ is $-X(x)\cos t$.
- [For μ > 0, the modal response is an oscillation at √μ](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md) and [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md): in the spatial variable, take $\mu=1$, $q_0=1$ and $v_0=-B$. Then $q=X+1$ satisfies $q''=-q$, giving $X''+X=-1$ as required for the particular solution.

## Expansion

Attach the piecewise-smooth reflected-wave construction used for the correction in Example 5.3.1, equation (5.10), pp. 288–289, without assuming the odd periodic extension is twice differentiable at every join.

## Related topics

- [Normal modes of a string with fixed ends](../normal-modes-of-a-string-with-fixed-ends.md): its classical d’Alembert theorem assumes the initial profile’s second derivative vanishes at the endpoints. The free initial profile here does not satisfy that hypothesis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §5.3.1, Example 5.3.1, pp. 288–289, especially equation (5.10) and Figure 5.4, p. 289; §4.8.2, equation (4.17), p. 253, for the reflected free wave and §4.8.4, p. 256, for the limitation on classical derivatives of reflected profiles.
