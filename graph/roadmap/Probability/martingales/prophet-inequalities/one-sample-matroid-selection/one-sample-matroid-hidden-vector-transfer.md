# Transfer of a hidden-vector guarantee to a one-sample matroid rule

Let $M$ be a matroid on the full labelled set $[n]$, let $A$ be a hidden-vector rule with seed law $\nu$ on a finite bit-string space, and let $c\in\mathbb R$. Suppose that for every nonnegative fixed vector $w$, every seed $r$, every permutation $\pi$ and every prefix, the hidden rule's accepted set is independent. Write $H(w,r,\pi)$ for its reward, excluding the observation mask. Suppose its expected worst-order reward satisfies

$$
\mathbb E_{r\sim\nu}\!\left[\min_{\pi}H(w,r,\pi)\right]\ge c\,\operatorname{OPT}_M(w)
\qquad\text{for every nonnegative }w.
$$

Now take measurable sample and value vectors $S,V$ on a probability space, jointly independent over all $2n$ coordinates, with both vectors nonnegative almost surely and $S_e,V_e$ identically distributed for each label $e$. Take a measurable seed $R$ of law $\nu$, independent of $(S,V)$, and suppose $\operatorname{OPT}_M(V)$ is integrable. For every measurable arrival permutation, including one chosen from all the samples, values and seed, the one-sample simulation of $A$ has integrable reward $Y$ and

$$
\mathbb E[Y]\ge c\,\mathbb E[\operatorname{OPT}_M(V)].
$$

The minimum in the hypothesis is inside the seed expectation; an expected bound for each fixed permutation is not this hypothesis.

## Depends on

- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Hidden Rule](../hidden-rule.md)
- [Hidden-rule feasibility](../feasible-3.md)
- [Arrival Order](../arrival-order.md)
- [Reward](../reward-2.md): hidden-vector reward.
- [Reward](../reward.md): one-sample reward.
- [Offline Optimum](../offline-optimum.md)
- [Simulation of a hidden-vector matroid rule from one sample per label](one-sample-matroid-simulation.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): expectation and integrability.
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Weights](../weights.md)
- [Bit Seed](../bit-seed.md)
- [Pushforward law of a probability measure](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [The joint law of a seed and the weights glued along its mask](seed-mask-glued-vector-joint-law.md)
- [Accepted prefixes of the one-sample matroid simulation](one-sample-matroid-simulation-prefix-agreement.md)
- [Reward of the one-sample matroid simulation](one-sample-matroid-simulation-reward.md)
- [Integrability of a feasible one-sample matroid reward](one-sample-matroid-reward-integrable.md)
- [Reward le offline Optimum](../reward-le-offline-optimum.md)
- [Feasibility of the one-sample matroid simulation](one-sample-matroid-simulation-feasible.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Expansion

Link the measurability of the minimum over the finite permutation set (`measurable_hiddenWorstReward`, `Simulation.lean`, lines 246–255), its integrability on the product space, and the product-integral bound ([`Gluing.lean`, lines 15–46](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L15-L46)). Also link the measurability of the finite offline optimum ([`measurable_optimum`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Information.lean#L47-L59)), used when moving its integral to the value law. The fixed-vector lower bound is a hypothesis of this transfer, not a conclusion about a particular matroid algorithm.

## Sources

- [Pinned `OAI.MatroidProphet.oneSample_of_hidden`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L63-L104). The integrable product and its lower bound are in [lines 15–46](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L15-L46); the prefix feasibility of the simulation is [lines 196–209](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L196-L209). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, pp. 4–5.
