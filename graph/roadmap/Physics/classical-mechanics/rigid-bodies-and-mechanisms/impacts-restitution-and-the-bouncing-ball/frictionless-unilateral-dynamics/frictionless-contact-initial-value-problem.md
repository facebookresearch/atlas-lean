# Frictionless contact initial value problem

Fix a time horizon $T>0$, an open configuration domain $Q\subseteq\mathbb R^d$, a smooth symmetric positive definite kinetic matrix $M(q)$, a continuous generalized force $f(t;q,v)$ with values in the dual of $\mathbb R^d$, and gap functions $\phi_1,\ldots,\phi_n$ of class $C^1$ with independent active differentials at all feasible configurations. Fix a compatible frictionless law $F$ and an admissible initial state $(q_0,v_0)$.

A **solution** consists of a motion $q:[0,T]\to Q$ with measure acceleration and one nonnegative finite Radon measure $\lambda_\alpha$ on $(0,T)$ per constraint. The reaction measures carry no endpoint data: their extensions by zero to $[0,T]$ have no atoms at either endpoint. The one-sided velocities have bounded variation. Require $q(0)=q_0$ and $\dot q^+(0)=v_0$. At every time each gap is nonnegative, and $\lambda_\alpha$ is supported on the times when $\phi_\alpha(q(t))=0$. Impose $\dot q^+(t)=F(q(t),\dot q^-(t))$ for $0<t<T$. The initial datum is outgoing; the terminal velocity is the incoming trace.

For kinetic energy $K(q,v)=v^\top M(q)v/2$, the equation of motion in each coordinate $i$ is the equality of measures on $(0,T)$

$$
d\big(\partial_{v_i}K(q,\dot q)\big)-\partial_{q_i}K(q,\dot q)\,dt
=f_i(t;q,\dot q^-)\,dt+\sum_{\alpha=1}^n\partial_i\phi_\alpha(q)\,d\lambda_\alpha.
$$

Here $d$ on the left denotes the distributional time derivative of momentum along the motion, with velocities understood by their available one-sided traces. The symbol $dt$ denotes Lebesgue measure. In the densities use the left velocity. The left side denotes component $i$ of the mass matrix applied to the covariant acceleration for the kinetic metric.

If a solution is continued past a former terminal time $s$, that time becomes interior. Keep the previous motion through $s$ and the old measures on $(0,s)$. Take the outgoing velocity at $s$ from the impact law applied to the incoming trace. Include at $s$ the nonnegative reaction atoms supported on the active constraints that satisfy

$$
\sum_{\alpha\in J(q(s))}d\phi_\alpha(q(s))\,\lambda_\alpha(\{s\})
=M(q(s))\bigl(\dot q^+(s)-\dot q^-(s)\bigr),
$$

where $J(q(s))$ is the active index set. Continue from the outgoing state without a second copy of this impulse.

## Depends on

- [Admissible states for unilateral constraints](admissible-states-for-unilateral-constraints.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Compatible frictionless impact law](compatible-frictionless-impact-law.md)
- [Motion with measure acceleration](motion-with-measure-acceleration.md)
- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

- [Action of a differential operator on distributions](../../../../../Analysis/distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md): on the open time interval, with the first or second time derivative acting on each component.
- [Regular measure](../../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md): the Radon convention for positive Borel measures on the open time interval, here with finite mass.

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=9), *C. R. Mécanique* 346 (2018), §2, p. 224, for velocities of bounded variation; §4.1, p. 228, for the kinetic energy and coordinate expression for generalized acceleration; §4.2, p. 229, for the reaction; §4.3, p. 230, Problem P3, for the motion and contact conditions. P3 uses closed-interval notation; the interior measure and continuation conventions are explicit here.
