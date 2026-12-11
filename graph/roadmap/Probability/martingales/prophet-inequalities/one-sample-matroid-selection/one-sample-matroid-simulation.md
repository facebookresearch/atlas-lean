# Simulation of a hidden-vector matroid rule from one sample per label

Fix integers $n,b\ge0$ and a hidden-vector rule on $[n]$ with bit-string seed $r\in\{0,1\}^b$, observation mask $J(r)$ and measurable core. The core takes the seed, a vector of side information, and a labelled weight prefix through the current arrival. The hidden-vector rule supplies the weight on each label in the mask and zero elsewhere as side information, and never selects a label in the mask.

The one-sample simulation is the rule with the same seed space defined as follows. Its input includes a real sample vector $s$ and the inclusive labelled prefix of the actual value vector. It rejects a current label in $J(r)$. For any other current label it calls the core with the same seed, side information $s_e$ on $J(r)$ and zero elsewhere, and the supplied prefix with each masked label's value replaced by its sample; the other entries and all labels are unchanged. This defines a jointly measurable Boolean decision for each arrival rank. The rule uses no actual values beyond the supplied prefix.

## Depends on

- [Bit Seed](../bit-seed.md)
- [Hidden Rule](../hidden-rule.md)
- [Observed](../observed.md)
- [Prefix](../prefix.md)
- [One Sample Rule](../one-sample-rule.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Weights](../weights.md)

## Proof depends on

None listed.

## Expansion

Isolate the jointly measurable evaluation of a sample at the supplied label, the measurable replacement of masked prefix entries, and the measurable masked side vector ([`measurable_weight_eval`, `measurable_simulationHistory`, and `measurable_observed`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L108-L138)).

## Sources

- [Pinned `OAI.MatroidProphet.sampleSimulation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L108-L157). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, proof on p. 5 (sample-only implementation).
