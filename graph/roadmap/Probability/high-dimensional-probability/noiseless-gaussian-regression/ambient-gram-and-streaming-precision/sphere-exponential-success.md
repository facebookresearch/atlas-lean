# Exponential angular success bound under the uniform sphere prior

Let the memory $M$ and horizon $T$ be nonnegative integers. Use a seeded learner with $2^M$ states, exact labels from fresh independent standard Gaussian rows, unit output and early stopping through horizon $T$. The seed has an arbitrary probability law, independent of the prior signal and rows. At initialization and at each step the learner draws a stop bit and a state, with transitions depending only on the seed-selected rule, current state, time and current row/label pair. The conditional unit-output law depends only on the seed-selected rule, terminal time and terminal state. For the specified prior the policy is admissible: for almost every seed each transition atom is almost everywhere measurable for Gaussian row law times Lebesgue label measure, and for every measurable signal/output test in $[0,1]$ the recursively averaged test is almost everywhere measurable for the prior times the seed–row product. Here almost-everywhere measurability means agreeing almost everywhere with a measurable function under the specified measure. The success quantities are integrals of the recursively averaged test under that product, using the nonnegative lower integral. For $S_{\rm ang}$ the test is $\arccos\langle s,v\rangle\le\varepsilon$; for $S_{\rm chord}$ it is $\|s-v\|\le\varepsilon$. Write $b(T,q)=\lceil T/q\rceil$ for positive integer block width $q$.

There are $C>0$ and a positive integer $d_0$ such that for $d\ge d_0$ and $0<\varepsilon\le1/10$, with admissibility for the uniform sphere prior,

$$
S_{\rm ang}\le\min\left\{1,\ \left[2\varepsilon\exp\!\left(C(1+M/d^2)b(T,\lfloor(d-1)/8\rfloor)\right)\right]^{(d-1)/2}\right\}.
$$

There is no upper bound on $M$ in this finite-horizon probability inequality. The dimension threshold may be chosen so that the block width is positive.

## Depends on

- [Sphere Law](../sphere-law.md)
- [Completed-rule Gaussian policies and prior-dependent admissibility](../models/completed-early-stopping-policy.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Angular error](../angular-error.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Angular and chord success bounds for a finite Gaussian stream](sphere-ellipsoid-success.md)

## Expansion

Isolate the positive-horizon arithmetic that changes the block width from $\lfloor d/8\rfloor$ to $\lfloor(d-1)/8\rfloor$ and the separate zero-horizon cap bound; neither is a new assumption of the estimate.

## Sources

- [Selected bound, zero-horizon case and `source_stream_success`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelStream.lean#L21-L67)
- [Monotonicity in the block width](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/StreamArithmetic.lean#L24-L29)
- [Absorbing the finite-horizon factors](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/StreamArithmetic.lean#L62-L120)
