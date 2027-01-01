# Equivalence to a regular language and inclusion are undecidable for automata with delay blocks

**Corollary (Chatterjee, Henzinger and Prabhu).** The following problems are undecidable: no multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) them, for automata with delay blocks coded as on the [definition page](automata-with-delay-blocks.md) and deterministic finite automata with natural-number states and letters coded in the same way, by the standard coding of finite lists of natural numbers.

1. Given an [automaton with delay blocks](automata-with-delay-blocks.md) $\mathcal A$ with output alphabet $\Sigma$ and a [deterministic finite automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md) over $\Sigma$, whether $U(\mathcal A)$ equals the [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) $R$ that the automaton accepts.
2. Given automata with delay blocks $\mathcal A$ and $\mathcal A'$, whether $U(\mathcal A) \subseteq U(\mathcal A')$.

## Depends on

- [Automata with delay blocks](automata-with-delay-blocks.md)
- [Deterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of automata with delay blocks is undecidable](universality-of-automata-with-delay-blocks.md)
- [The language of an ε-NFA is the untimed language of an automaton with delay blocks](regular-languages-are-adb-languages.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, *Finite automata with time-delay blocks*, Proceedings of the Tenth ACM International Conference on Embedded Software (EMSOFT 2012), ACM, 2012, pp. 43–52, doi:10.1145/2380356.2380370 (not read; unverified), read as the extended version arXiv:1207.7019v4, <https://arxiv.org/abs/1207.7019v4>, whose numbering is used here: Corollaries 1 and 2 with the proof of Corollary 2, and Theorem 3, p. 16. The source fixes no coding of automata; the page uses the one fixed on the definition page.
