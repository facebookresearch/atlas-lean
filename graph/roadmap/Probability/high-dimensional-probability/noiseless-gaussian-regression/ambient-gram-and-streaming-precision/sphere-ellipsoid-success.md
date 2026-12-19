# Angular and chord success bounds for a finite Gaussian stream

Let the memory $M$ and horizon $T$ be nonnegative integers. Use a seeded learner with $2^M$ states, exact labels from fresh independent standard Gaussian rows, unit output and early stopping through horizon $T$. The seed has an arbitrary probability law, independent of the prior signal and rows. At initialization and at each step the learner draws a stop bit and a state, with transitions depending only on the seed-selected rule, current state, time and current row/label pair. The conditional unit-output law depends only on the seed-selected rule, terminal time and terminal state. For the specified prior the policy is admissible: for almost every seed each transition atom is almost everywhere measurable for Gaussian row law times Lebesgue label measure, and for every measurable signal/output test in $[0,1]$ the recursively averaged test is almost everywhere measurable for the prior times the seed–row product. Here almost-everywhere measurability means agreeing almost everywhere with a measurable function under the specified measure. The success quantities are integrals of the recursively averaged test under that product, using the nonnegative lower integral. For $S_{\rm ang}$ the test is $\arccos\langle s,v\rangle\le\varepsilon$; for $S_{\rm chord}$ it is $\|s-v\|\le\varepsilon$. Write $b(T,q)=\lceil T/q\rceil$ for positive integer block width $q$.

Take the uniform sphere prior, $d\ge16$, $p=\lfloor d/8\rfloor$, and $0<\varepsilon\le1/10$. There are absolute constants $C,C_0\ge1$ such that, writing $b=b(T,p)$,

$$
S_{\rm ang}\le\min\left\{1,\ 4^d\varepsilon^{(d-1)/2}\bigl[C^d((p+2)2^M)^{1/p}\bigr]^b\right\},
$$

$$
S_{\rm chord}\le\min\left\{1,\ C_0^d\varepsilon^{d/2-1}\bigl[C^d((2p+4)2^M)^{1/p}\bigr]^b\right\}.
$$

The angular event is contained in the chord event at the same tolerance.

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

- [One Gaussian block propagates ambient growth on the sphere](sphere-weighted-gaussian-block.md)

## Informally uses

- [Local spherical mass of a terminal accuracy cap (integer-exponent analogue)](../terminal-accuracy-cap-mass.md)

## Expansion

Separate the real-exponent terminal chord-cap estimates from block iteration, the seedwise Borel version step, the stochastic stopping calculation, and the zero-horizon bound. The linked terminal-cap result gives the related integer-exponent estimate, not the two endpoint real coefficients needed here. Preserve the two different state factors.

## Sources

- [Seed-selected stochastic rule, completion and exact success tests](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelModel.lean#L56-L126)
- [Borel, completed and seed-averaged sphere bounds](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelSphere.lean#L25-L73)
- [Separate coefficient estimates and stopping factors](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelEllipsoid.lean#L19-L78)
- [Exact two-loss statement and `source_ellipsoid_success`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/KernelEllipsoid.lean#L84-L128)
- [Corollary B.8, pp. 35–36, (86)–(87); the Lean release specifies the all-tests admissibility interface](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=35) (accompanying preprint, 27 September 2026).
