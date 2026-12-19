# Reward of the one-sample matroid simulation

Let $A$ be a hidden-vector rule on $[n]$, $r$ a seed, $J(r)$ its mask, and $\pi$ any arrival permutation. For any real sample vector $s$ and value vector $v$, put $w_e=s_e$ on $J(r)$ and $w_e=v_e$ otherwise. The reward of the one-sample simulation of $A$ on $(r,s,v,\pi)$, calculated from the actual values $v$, is exactly the reward of the hidden-vector rule $A$ on $(r,w,\pi)$. This is a pointwise equality for all vectors, not only for nonnegative vectors and not only for randomly chosen orders.

## Depends on

- [Hidden Rule](../hidden-rule.md)
- [Arrival Order](../arrival-order.md)
- [Reward](../reward.md): one-sample reward.
- [Reward](../reward-2.md): hidden-vector reward.
- [Simulation of a hidden-vector matroid rule from one sample per label](one-sample-matroid-simulation.md)
- [Weights](../weights.md)
- [Bit Seed](../bit-seed.md)

## Proof depends on

- [Accepted prefixes of the one-sample matroid simulation](one-sample-matroid-simulation-prefix-agreement.md)

## Sources

- [Pinned `OAI.MatroidProphet.sampleSimulation_reward`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L185-L194). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, proof on p. 5 (the accepted weights are the actual weights).
