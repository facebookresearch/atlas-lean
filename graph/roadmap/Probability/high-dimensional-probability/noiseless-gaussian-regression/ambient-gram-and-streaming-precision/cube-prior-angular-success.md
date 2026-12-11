# Angular success at a finite horizon under the paired-coordinate cube prior

Let the memory $M$ and horizon $T$ be nonnegative integers. Use a seeded learner with $2^M$ states, exact labels from fresh independent standard Gaussian rows, unit output and early stopping through horizon $T$. The seed has an arbitrary probability law, independent of the prior signal and rows. At initialization and at each step the learner draws a stop bit and a state, with transitions depending only on the seed-selected rule, current state, time and current row/label pair. The conditional unit-output law depends only on the seed-selected rule, terminal time and terminal state. For the specified prior the policy is admissible: for almost every seed each transition atom is almost everywhere measurable for Gaussian row law times Lebesgue label measure, and for every measurable signal/output test in $[0,1]$ the recursively averaged test is almost everywhere measurable for the prior times the seed–row product. Here almost-everywhere measurability means agreeing almost everywhere with a measurable function under the specified measure. The success quantities are integrals of the recursively averaged test under that product, using the nonnegative lower integral. For $S_{\rm ang}$ the test is $\arccos\langle s,v\rangle\le\varepsilon$; for $S_{\rm chord}$ it is $\|s-v\|\le\varepsilon$. Write $b(T,q)=\lceil T/q\rceil$ for positive integer block width $q$.

There are $D\ge e$ and an integer $d_0\ge16$ such that for all $d\ge d_0$, $M\le d^2$ and $0<\varepsilon\le1/10$, a learner admissible at **every** probability prior on the sphere satisfies

$$
S_{\rm ang}\le\min\left\{1,\ D^{n(b(T,k)+1)}\,\varepsilon^{n/4}\right\}
$$

under the paired-coordinate cube prior from the completed-rule model, where $n=\lfloor d/2\rfloor$ and $k=\lfloor n/4\rfloor$. The exponent $n/4$ of $\varepsilon$ is real, unlike the block width $k$.

## Depends on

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

- [One Gaussian block propagates local mass on the paired-coordinate cube](cube-weighted-gaussian-block.md)

## Expansion

Link the terminal cube-cap coefficient, the stopped-rule iteration for the cube chart, and the estimate absorbing the terminal-time factor before declaring the finite-horizon proof ready.

## Sources

- [Cube-success bound with the real precision exponent](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeSuccess.lean#L21-L42)
- [Stochastic continuation, completion and cube-prior averaging](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelCube.lean#L51-L116)
- [Admissibility and constants of the selected cube conclusion](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeSuccess.lean#L47-L79)
- [Proposition 8.3, p. 24, (49), with the source proof of the precise stochastic interface in Lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=24) (accompanying preprint, 27 September 2026).
