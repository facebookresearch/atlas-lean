# Local energy law of the beam equation

Let $K>0$, let $\Omega\subseteq\mathbb R^2$ be open, and let $u(x,t)$ be a real function of class $C^4$ on $\Omega$ with $u_{tt}+Ku_{xxxx}=0$. Then on $\Omega$

$$
\partial_t\,\tfrac12\bigl(u_t^2+Ku_{xx}^2\bigr)=K\,\partial_x\bigl(u_{xt}u_{xx}-u_tu_{xxx}\bigr).
$$

If $x_1<x_2$ and $I$ is an open interval with $[x_1,x_2]\times I\subseteq\Omega$, then the energy between $x_1$ and $x_2$ is differentiable on $I$ and

$$
\frac{d}{dt}\,\frac12\int_{x_1}^{x_2}\bigl(u_t^2+Ku_{xx}^2\bigr)\,dx
=K\bigl(u_{xt}u_{xx}-u_tu_{xxx}\bigr)(x_2,t)-K\bigl(u_{xt}u_{xx}-u_tu_{xxx}\bigr)(x_1,t).
$$

So $K(u_tu_{xxx}-u_{xt}u_{xx})$ is the flux of energy in the direction of increasing $x$.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Compare the local law with the cited energy law for the biharmonic wave equation, in one space dimension and after rescaling time. The proof is one application of the product rule and one integration in $x$.

## Related topics

- [Which of three half-line beam boundary conditions conserve energy?](endpoint-power-for-three-half-line-beam-traces.md)

## Sources

- K. F. Graff, *Wave Motion in Elastic Solids*, Clarendon Press, 1975, Chapter 3 (not read; unverified): published background, for transverse waves in thin beams and their energy.
- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021, Example 14.1.3, (14.1.16)–(14.1.17), printed p. 396, for the local energy law of the biharmonic wave equation.
- The statement in this form, the integrated law on an interval and the proof are an independent calculation, derived here.
