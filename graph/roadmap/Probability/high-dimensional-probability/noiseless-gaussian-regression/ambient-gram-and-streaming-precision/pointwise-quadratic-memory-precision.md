# A pointwise precision lower bound at quadratic memory

Let the memory $M$ and horizon $T$ be nonnegative integers. Use a seeded learner with $2^M$ states, exact labels from fresh independent standard Gaussian rows, unit output and early stopping through horizon $T$. The seed has an arbitrary probability law, independent of the prior signal and rows. At initialization and at each step the learner draws a stop bit and a state, with transitions depending only on the seed-selected rule, current state, time and current row/label pair. The conditional unit-output law depends only on the seed-selected rule, terminal time and terminal state. For the specified prior the policy is admissible: for almost every seed each transition atom is almost everywhere measurable for Gaussian row law times Lebesgue label measure, and for every measurable signal/output test in $[0,1]$ the recursively averaged test is almost everywhere measurable for the prior times the seed–row product. Here almost-everywhere measurability means agreeing almost everywhere with a measurable function under the specified measure. The success quantities are integrals of the recursively averaged test under that product, using the nonnegative lower integral. For $S_{\rm ang}$ the test is $\arccos\langle s,v\rangle\le\varepsilon$; for $S_{\rm chord}$ it is $\|s-v\|\le\varepsilon$. Write $b(T,q)=\lceil T/q\rceil$ for positive integer block width $q$.

There are $c>0$ and an integer $d_0\ge16$ such that for $d\ge d_0$, $M\le d^2$ and $0<\varepsilon\le1/10$, assume the same seeded learner is admissible at every probability prior on the unit sphere. If for every fixed unit signal its angular success is at least $2/3$, then

$$
T\ge c d\log(1/\varepsilon).
$$

The fixed-signal successes integrate over the seed and rows, not over any signal prior. This is a lower bound under an every-signal guarantee, not a claim that each individual signal is hard.

## Depends on

- [Completed-rule Gaussian policies and prior-dependent admissibility](../models/completed-early-stopping-policy.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Angular error](../angular-error.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Exponential angular success bound under the uniform sphere prior](sphere-exponential-success.md)

## Informally uses

- [Reflection bounds angular success below a linear sample budget (related learner model)](../reflection-at-constant-accuracy.md)

## Expansion

The linked reflection page is for the related seeded learner interface. Isolate the reflection estimate for the exact completed-rule model and the averaging of fixed-signal tests before using a uniform-prior success bound. Keep the logarithmic extraction separate from the cube-prior probability estimate: the released proof uses the sphere prior.

## Sources

- [Pointwise clause of the selected all-prior statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeSuccess.lean#L52-L79)
- [Extraction using a linear baseline and the exponential estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/Precision.lean#L21-L82)
- [Averaging the pointwise guarantee and proving the lower bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/Precision.lean#L83-L114)
- [Reflection lower-budget obstruction in the completed-rule model](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/Reflection.lean#L157-L182)
- [Proposition 8.3, p. 24, (50); see also Corollary 1.4, p. 3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=24) (accompanying preprint, 27 September 2026).
