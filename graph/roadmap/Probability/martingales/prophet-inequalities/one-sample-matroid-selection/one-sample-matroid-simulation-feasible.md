# Feasibility of the one-sample matroid simulation

Let $M$ be a matroid on the full labelled set $[n]$ and $A$ a hidden-vector rule with a finite bit-string seed. Suppose that on every nonnegative weight vector, for every seed, order and prefix, the accepted set of $A$ after excluding its observed labels is independent in $M$. Then the one-sample simulation of $A$ is feasible for $M$: for every pair of nonnegative sample and value vectors, every seed, every order and every prefix, the accepted set is independent. The statement is pointwise and requires no probability law.

## Depends on

- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Feasible](../feasible-3.md): hidden-vector feasibility.
- [Feasible](../feasible-2.md): one-sample feasibility.
- [Simulation of a hidden-vector matroid rule from one sample per label](one-sample-matroid-simulation.md)
- [Hidden Rule](../hidden-rule.md)
- [Weights](../weights.md)
- [Bit Seed](../bit-seed.md)
- [Arrival Order](../arrival-order.md)

## Proof depends on

- [Accepted prefixes of the one-sample matroid simulation](one-sample-matroid-simulation-prefix-agreement.md)

## Sources

- [Pinned `OAI.MatroidProphet.sampleSimulation_feasible`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Simulation.lean#L196-L209), used in [`oneSample_of_hidden`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Gluing.lean#L90-L91). [Kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §2, Lemma 2.2, proof on p. 5 (feasibility by agreement of the executions).
