# The joint law of a seed and the weights glued along its mask

Let $n,b\ge0$, $E=[n]$, and let $B=\{0,1\}^b$ be the finite seed space with all subsets measurable. On a probability space let $S,V$ be measurable real vectors indexed by $E$ with jointly independent coordinates $(S_e,V_e)_{e\in E}$, all $2n$ coordinates taken together. For every $e$, assume $S_e$ and $V_e$ have the same law. Let $R$ be a measurable $B$-valued seed with law $\nu$, independent of the pair $(S,V)$. Fix any function $J$ from seeds to subsets of $E$ and set

$$
W_e=\begin{cases}S_e,&e\in J(R),\\ V_e,&e\notin J(R).\end{cases}
$$

Then $(R,W)$ is measurable and its joint law is $\nu\otimes\mathcal L(V)$, where $\mathcal L(V)$ is the law of $V$. In particular the glued vector has the law of the value vector and is independent of the entire seed, even though the mask depends on that seed. No nonnegativity, integrability or arrival assumption is needed for this law.

## Depends on

- [Bit Seed](../bit-seed.md)
- [Weights](../weights.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Pushforward law of a probability measure](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Expansion

Isolate the equality of the glued and actual vector laws for a fixed mask ([`glue_fixed_law`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L30-L67)), the measurability of gluing with the seed-dependent mask ([`measurable_glue_seed`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L23-L28)), and the product-measure transport for a measurable family of maps with the same pushforward on each seed fiber ([`glue_seed_joint_law`, lines 80–93](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L80-L93)).

## Sources

- [Pinned `OAI.MatroidProphet.glue_seed_joint_law`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L10-L93); the named proof is used by [`oneSample_of_hidden`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L63-L104). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, proof on p. 5 (joint law of the seed and glued vector).
