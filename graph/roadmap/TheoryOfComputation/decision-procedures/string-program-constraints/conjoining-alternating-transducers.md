# Conjoining alternating transducers on at most one shared variable

Let $A(\bar x)$ and $B(\bar y)$ be succinct alternating finite transducer constraints over the same input bits. Each list of track variables has no repetition, and the two lists have at most one variable in common. Take disjoint state sets and disjoint sets of epsilon bits for the two transducers. Let $\bar z$ list each variable in their union once.

Align tracks by their variable in $\bar z$, leaving newly added tracks unconstrained. For the synchronization step, saturate each transducer with self-loops that take an empty move on all tracks, using the other transducer's epsilon bits. Intersect the resulting automata on encoded letters: take the union of their states and transition maps and conjoin their initial formulas and their final formulas, respectively. The resulting constraint on $\bar z$ is equivalent to $A(\bar x)\wedge B(\bar y)$: it recognizes precisely the assignments whose restrictions satisfy both inputs.

## Depends on

- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)

## Proof depends on

None.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §5, “Translation of conjunctions to AFTs”, Lemma 5.1; §4.2 for the intersection operation.
