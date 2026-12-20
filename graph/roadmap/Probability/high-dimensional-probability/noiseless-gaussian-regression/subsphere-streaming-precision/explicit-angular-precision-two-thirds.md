# Explicit subquadratic-memory sample bound at success two-thirds

An admissible seeded learner with subquadratic memory needs at least $2^{-16}d\log_2(1/\varepsilon)$ rows for success at least $2/3$ under the sphere prior or at each fixed signal.

Let $M:\mathbb N\to\mathbb N$ satisfy $M(d)=o(d^2)$ as $d\to\infty$. There is a natural threshold $d_0$ such that the following holds for every $d\ge d_0$, every natural horizon $T$, and every real $0<\varepsilon\le1/10$.

A seed $\omega$ has any probability law $\rho$ on a measurable space and selects a rule. At initialization and at each update the rule gives a PMF on a Boolean stop bit and one of $2^{M(d)}$ states. At step $t$ an active state is updated using its current state and $(x_t,\langle x_t,s\rangle)$, with independent standard Gaussian rows in $\mathbb R^d$ and unit signal $s$. A stop fixes the time and state, including a possible stop at initialization; any active state at $T$ gets terminal time $T$. The rule has a probability measure on the unit sphere for each terminal time and state. Let $q_\varepsilon(s,\omega,x)$ be the mass of output vectors $y$ with $\arccos\langle y,s\rangle\le\varepsilon$ after iterating the rule and binding that final output measure.

For $\rho$-almost every seed, require each transition atom map at every time and state to be almost-everywhere measurable for the product of the standard Gaussian row law and Lebesgue label measure. For **every real radius**, require the conditional success to be almost-everywhere measurable both in seed and row array for each fixed signal and jointly in unit signal, seed and row array for the sphere prior. These hypotheses apply to both success branches.

Let $P_s(\varepsilon)$ be the nonnegative lower integral of $q_\varepsilon$ under the seed–row product law for fixed $s$, and $P_{\rm av}(\varepsilon)$ its nonnegative lower integral under the uniform unit-sphere law times the seed–row product law. If $P_{\rm av}(\varepsilon)\ge2/3$ or $P_s(\varepsilon)\ge2/3$ for every unit $s$, then

$$
T\ge 2^{-16}d\log_2(1/\varepsilon).
$$

This is the subquadratic-memory statement for the specified randomized stopping model, not a bound for all fixed quadratic budgets.

## Expansion

Isolate the completed-rule Borel version, the independent tape realization preserving this experiment’s conditional success, pointwise-to-prior averaging, and the old-model precision bound with its explicit base-two constant. The related quadratically bounded or larger-threshold learner statements do not supply these steps.

## Depends on

- [Finite kernel learner](../finite-kernel-learner.md)
- [Completed rules](../completed-rules.md)
- [Sphere law](../sphere-law.md)
- [Conditional success](../conditional-success.md)
- [Joint success measurability](../joint-success-measurable.md)
- [Seeded pointwise success](../seeded-pointwise-success.md)
- [Angular error](../angular-error.md)
- [Unit Sphere](../unit-sphere.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Observation Reference](../observation-reference.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

None listed.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.explicit_precision`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Kernels/Precision.lean#L866-L890).
- [Stopping experiment and the exact proposition `ExplicitPrecision`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L10-L107).
