# Conjoining alternating transducers on at most one shared variable

Let $A(\bar x)$ and $B(\bar y)$ be succinct alternating finite transducer constraints over the same input alphabet. Each list of track variables has no repetition, and the two lists have at most one variable in common. Let $\bar z$ list each variable of their union once.

There is an alternating finite transducer $C$ on $\bar z$ such that, for every assignment $\iota$ of words to these variables,

$$
C(\iota(\bar z))\quad\Longleftrightarrow\quad A(\iota(\bar x))\ \wedge\ B(\iota(\bar y)).
$$

The equivalence concerns the **words** on the tracks, after empty moves are erased. When the variable lists are disjoint the two restrictions of the assignment are independent.

## Depends on

- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)

## Proof depends on

None.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §5, “Translation of conjunctions to AFTs”, Lemma 5.1 (equivalence on assignments); Example 5.2 illustrates synchronization with one shared variable and distinct epsilon bits.
