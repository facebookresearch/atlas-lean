# Frictionless contact initial value problem

Fix a time horizon $T>0$, an open configuration domain $Q\subseteq\mathbb R^d$, a smooth symmetric positive definite kinetic matrix $M(q)$, a continuous generalized force $f(t;q,v)$ with values in the dual of $\mathbb R^d$, and gap functions $\phi_1,\ldots,\phi_n$ of class $C^1$ with independent active differentials at all feasible configurations. Fix a compatible frictionless law $F$ and an admissible initial state $(q_0,v_0)$.

A **solution** consists of a motion $q:[0,T]\to Q$ with measure acceleration and one nonnegative finite Radon measure $\lambda_\alpha$ per constraint. The one-sided velocities have bounded variation. Require $q(0)=q_0$ and $\dot q^+(0)=v_0$. At every time each gap is nonnegative, and $\lambda_\alpha$ is supported on the times when $\phi_\alpha(q(t))=0$. Impose $\dot q^+(t)=F(q(t),\dot q^-(t))$ wherever both sides are defined.

For kinetic energy $K(q,v)=v^\top M(q)v/2$, the equation of motion in each coordinate $i$ is the equality of measures

$$
d\big(\partial_{v_i}K(q,\dot q)\big)-\partial_{q_i}K(q,\dot q)\,dt
=f_i(t;q,\dot q^-)\,dt+\sum_{\alpha=1}^n\partial_i\phi_\alpha(q)\,d\lambda_\alpha.
$$

Here $d$ on the left denotes the distributional time derivative of momentum along the motion, with velocities understood by their available one-sided traces. The symbol $dt$ denotes Lebesgue measure. In the densities use the left velocity. The left side denotes component $i$ of the mass matrix applied to the covariant acceleration for the kinetic metric.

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

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=9), *C. R. Mécanique* 346 (2018), §2, p. 224, for velocities of bounded variation; §4.1, p. 228, for the kinetic energy and coordinate expression for generalized acceleration; §4.2, p. 229, for the reaction; §4.3, p. 230, Problem P3, for all four requirements on the motion and measures.
