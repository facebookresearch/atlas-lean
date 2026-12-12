# Nonemptiness is undecidable in every fixed dimension at least three

Fix $m\ge 3$. There is no algorithm that takes a finite description of a [reset-free non-global Parikh tree automaton](pathwise-parikh-tree-automata.md) $\mathcal A$ of dimension $m$ and decides whether $L(\mathcal A)\ne\varnothing$. The input specifies the finite states, the initial state, the ranked alphabet, the transitions with their natural-number increment vectors, and the leaf constraint as a finite union of linear sets given by bases and periods. Nonemptiness asks whether *some* finite tree is generated, not whether a particular input tree is accepted.

## Depends on

- [Non-global Parikh tree automata and their languages](pathwise-parikh-tree-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of zero-to-zero acceptance of two-counter machines](zero-to-zero-acceptance-is-undecidable.md)
- [Equivalence of machine acceptance and nonemptiness of its three-counter simulation](simulation-acceptance-equivalence.md)
- [Passing from three counters to a larger fixed dimension](larger-fixed-dimensions.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, pp. 113–114, Theorem 2.
