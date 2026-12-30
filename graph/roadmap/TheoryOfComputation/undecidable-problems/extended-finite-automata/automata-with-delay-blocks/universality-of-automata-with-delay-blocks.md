# Universality of automata with delay blocks is undecidable

Automata with delay blocks generate untimed languages whose universality is undecidable.

**Theorem (Chatterjee, Henzinger and Prabhu).** No multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given an [automaton with delay blocks](automata-with-delay-blocks.md) $\mathcal A$ with output alphabet $\Sigma$, coded as on that page, whether its untimed language is everything, $U(\mathcal A) = \Sigma^*$.

## Depends on

- [Automata with delay blocks](automata-with-delay-blocks.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)

## Expansion

A good expansion adds a page for the source's construction of an automaton with delay blocks whose untimed language is the set of invalid computations of a Turing machine, in the proof of Proposition 14, pp. 15–16.

## Remarks

The source's claims beyond the statement above. Whether the timed language of an ADB is empty can be decided in linear time (Proposition 12, p. 15).

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*, Proceedings of the Tenth ACM International Conference on Embedded Software (EMSOFT 2012), ACM, 2012, pp. 43–52, doi:10.1145/2380356.2380370 (not read; unverified), read as the extended version arXiv:1207.7019v4, <https://arxiv.org/abs/1207.7019v4>, whose numbering is used here: Proposition 14 and its proof, pp. 15–16; Theorem 3, p. 16.
