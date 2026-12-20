# Accepted prefixes of the one-sample matroid simulation

Let $A$ be a hidden-vector rule on $[n]$ and $J(r)$ its mask for a seed $r$. For any real sample and value vectors $s,v$, define $w$ by $w_e=s_e$ on $J(r)$ and $w_e=v_e$ off the mask. For any arrival permutation $\pi$ and every nonnegative integer $t$, taking all arrivals when $t\ge n$, the accepted set after $t$ arrivals of the one-sample simulation of $A$ with inputs $(r,s,v,\pi)$ is precisely the accepted set of $A$ with inputs $(r,w,\pi)$, after excluding the masked labels as in the hidden-vector rule. No probability law, sign restriction or matroid feasibility hypothesis is needed for this equality.

## Depends on

- [Hidden Rule](../hidden-rule.md)
- [Arrival Order](../arrival-order.md)
- [Accepted Through](../accepted-through.md): one-sample accepted set.
- [Accepted Through](../accepted-through-2.md): hidden-vector accepted set with masked labels excluded.
- [Simulation of a hidden-vector matroid rule from one sample per label](one-sample-matroid-simulation.md)
- [Weights](../weights.md)
- [Bit Seed](../bit-seed.md)

## Proof depends on

- [Observed congr](../observed-congr.md)

## Sources

- [Pinned `OAI.MatroidProphet.sampleSimulation_acceptedThrough`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L159-L183). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, proof on p. 5 (agreement of the two executions).
