# Motion with measure acceleration

For $T>0$ and a configuration domain $Q\subseteq\mathbb R^d$, a **motion with measure acceleration** on $[0,T]$ is a continuous path $q:[0,T]\to Q$ whose second distributional time derivative is a finite vector Radon measure on $(0,T)$. No endpoint atoms are included. Componentwise, the acceleration on the interior is represented by signed measures $\mu_i$ with

$$
\int_0^T q_i(t)\,\eta''(t)\,dt=\int_{(0,T)}\eta(t)\,d\mu_i(t)
$$

for every smooth real test function $\eta$ compactly supported in $(0,T)$ and each coordinate $i$. The notations $\dot q^-$ and $\dot q^+$ refer to the left and right velocities, respectively, on the sides available in the interval.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

- [Action of a differential operator on distributions](../../../../../Analysis/distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md): on the open time interval, with the first or second time derivative acting on each component.
- [Real-valued signed measure with regular total variation](../../../../../MeasureTheory/signed-vector-measures/regular-signed-measure-subspace-and-continuous-i/regular-signed-measure.md): each acceleration component has finite regular total variation.
- [Regularity predicate for vector-measure variation](../../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/has-regular-variation.md): the finite vector measure formed by the components.

## Sources

- P. Ballard and A. Charles, [*An overview of the formulation, existence and uniqueness issues for the initial value problem raised by the dynamics of discrete systems with unilateral contact and dry friction*](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/j.crme.2017.12.010.pdf#page=3), *C. R. Mécanique* 346 (2018), §2, p. 224, before Problem P1, for the distributional definition and the one-sided velocities; §3, p. 226, and §4.3, Problem P3, p. 230, for vector and configuration-valued motions.
