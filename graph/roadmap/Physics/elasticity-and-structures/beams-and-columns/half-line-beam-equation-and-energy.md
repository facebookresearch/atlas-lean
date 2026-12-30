# The beam equation on the half-line and its energy

Let $K>0$ and let $I\subseteq\mathbb R$ be an open interval of times. The *beam equation on the half-line* for a real function $u(x,t)$ is

$$
u_{tt}+Ku_{xxxx}=0\qquad(x>0,\ t\in I).
$$

A solution is *smooth up to $x=0$* if $u$ is smooth on $(0,\infty)\times I$ and $u$ itself and each of its partial derivatives $\partial_t^a\partial_x^bu$, $a,b\ge0$, extends to a continuous function on $[0,\infty)\times I$. The values at $x=0$, also called traces, are those of the extensions. Differentiation in time commutes with taking traces: $t\mapsto\partial_x^bu(0,t)$ is smooth with the derivatives $\partial_t^a\partial_x^bu(0,t)$. It *decays rapidly, locally uniformly in time* if for all integers $a,b,N\ge0$ and every compact $J\subset I$

$$
\sup_{x>0,\ t\in J}(1+x)^N\bigl|\partial_t^a\partial_x^bu(x,t)\bigr|<\infty .
$$

The *energy* of a solution with both properties at the time $t\in I$ is the finite number

$$
E(t)=\frac12\int_0^\infty\bigl(u_t^2+Ku_{xx}^2\bigr)\,dx .
$$

The first term is the kinetic energy and the second the bending energy, for units in which the mass per unit length is $1$ and the bending stiffness is $K$. No condition at the end $x=0$ is part of the definition.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

The page gives definitions. The finiteness of the energy and the remark on traces use:

- Integrability of $(1+x)^{-2}$ on the half-line $x>0$ (`integrableOn_Ioi_rpow_of_lt` in Mathlib, after the translation $y=1+x$), for the finite energy
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), in the time variable, for the traces

## Expansion

Compare the equation and the energy with the cited problem and with the book of Graff. The conventions on smoothness and decay are those of the page on [three boundary conditions](endpoint-power-for-three-half-line-beam-traces.md), written out.

## Related topics

- [Beam Mode Energy](beam-modes-simply-supported-mode-and-clamped-fre/beam-mode-energy.md), the energy on an interval $[0,L]$ with a mass per unit length and a bending stiffness

## Sources

- K. F. Graff, *Wave Motion in Elastic Solids*, Clarendon Press, 1975, Chapter 3 (not read; unverified): published background, for the equation of transverse vibrations of a thin beam.
- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=100), University of Toronto APM346, snapshot of 7 June 2021, Problems to §2.7, Problem 2, printed p. 90, for the beam equation on the half-line and its energy.
