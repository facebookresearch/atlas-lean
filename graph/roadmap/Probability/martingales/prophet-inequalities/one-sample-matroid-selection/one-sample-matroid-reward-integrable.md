# Integrability of a feasible one-sample matroid reward

Fix a matroid $M$ on the full set $[n]$ and a measurable one-sample rule that is feasible for every nonnegative sample and value vector and every seed, prefix and permutation. On a measurable space equipped with a measure $\mu$, take measurable sample and value vectors $S,V$, a measurable bit-string seed $R$, and a measurable arrival permutation $\pi$. Suppose both vectors have nonnegative coordinates $\mu$-almost everywhere. If $\operatorname{OPT}_M(V)$ is integrable, then the total value accepted by the rule on $(R,S,V,\pi)$ is integrable. No probability, independence, matching-law, or separate integrability assumption on the coordinates is required.

## Depends on

- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [One Sample Rule](../one-sample-rule.md)
- [Feasible one-sample rule](../feasible-2.md)
- [Offline Optimum](../offline-optimum.md)
- [Reward](../reward.md)
- [Arrival Order](../arrival-order.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): expectation and integrability.
- [Weights](../weights.md)
- [Bit Seed](../bit-seed.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Reward le offline Optimum](../reward-le-offline-optimum.md)

## Expansion

Link the measurability of the reward as a function of the arrival order, the seed and the two vectors ([`measurable_reward`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Information.lean#L116-L119), from [`measurable_reward_fixed_order`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Information.lean#L101-L114)), and the integrability of an almost-everywhere strongly measurable function whose norm is bounded almost everywhere by an integrable function; [`integrable_feasible_reward`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L56-L61) uses both with the bound by the offline optimum.

## Sources

- [Pinned `OAI.MatroidProphet.integrable_feasible_reward`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L48-L61), used by `oneSample_of_hidden` at lines 90–91. [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, final paragraph of the proof on p. 5 (domination by the offline optimum).
