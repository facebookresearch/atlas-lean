# For timed Büchi automata, determinizability and complementability are Π¹₁-hard

Deciding whether a timed Büchi automaton is equivalent to a deterministic one, or whether the complement of its timed language is accepted by a timed Büchi automaton, is $\Pi^1_1$-hard, so both problems lie beyond the arithmetical hierarchy.

**Theorem.** The following problems are [$\Pi^1_1$](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard. For a given [timed Büchi automaton](../timed-buchi-automata.md) $\mathcal{A}$, determine whether

1. $L_\omega(\mathcal{A})$ is accepted by a [deterministic](../deterministic-timed-automata.md) timed Büchi automaton;
2. the complement of $L_\omega(\mathcal{A})$ is accepted by a timed Büchi automaton.

In particular both problems are undecidable. Following the source, an infinite timed word is a sequence $t_1 a_1 t_2 a_2 \cdots$ of positive delays and letters, with no condition that time diverges, and complements are taken in the set of all such words.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Timed words and timed languages](../timed-words-and-timed-languages.md)
- [Deterministic timed automata](../deterministic-timed-automata.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md)
- [Deterministic timed Muller automata are closed under Boolean operations](../deterministic-timed-muller-automata-are-closed-under-boolean.md)
- [Timed Büchi and timed Muller automata accept the same timed languages](../timed-buchi-and-timed-muller-automata-are-equally-expressive.md)

## Expansion

The proof uses the finite-word language of two occurrences of one letter exactly one time unit apart, which is timed regular with a complement no timed automaton accepts; this folder has no page for it yet. It also uses the closure of the languages of deterministic timed Muller automata under complement, which the source attributes to Alur and Dill.

The prerequisites linked above are stated for timed words whose time stamps strictly increase without bound, while the source's words have positive delays and need not diverge. A good expansion adds pages stating universality of timed Büchi automata as $\Pi^1_1$-hard over all infinite timed words, divergent or not, and the closure of deterministic timed Muller automata and the equivalence of timed Büchi and timed Muller automata over those words.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Theorem 9 with its proof, and Section 2 for the timed words it uses.
