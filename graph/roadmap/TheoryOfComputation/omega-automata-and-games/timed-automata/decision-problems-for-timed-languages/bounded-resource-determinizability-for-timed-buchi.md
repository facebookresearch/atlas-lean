# Bounded-resource determinizability and complementability for timed Büchi automata are Π¹₁-hard

Fixing in advance how many clocks and how large a constant the witness may use does not make either question easier.

Write $TBA(n, K)$ for the [timed Büchi automata](../timed-buchi-automata.md) with at most $n$ clocks and constants at most $K$.

**Theorem.** The following problems are [$\Pi^1_1$](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-hard.

1. Given a timed Büchi automaton $\mathcal{A}$ and nonnegative integers $n, K$, does there exist $\mathcal{B} \in TBA(n, K)$ with $L_\omega(\mathcal{B})^c = L_\omega(\mathcal{A})$?
2. Given a timed Büchi automaton $\mathcal{A}$ and nonnegative integers $n, K$, does there exist a deterministic $\mathcal{B} \in TBA(n, K)$ with $L_\omega(\mathcal{B}) = L_\omega(\mathcal{A})$?

The source infers both from the proof of the unrestricted result, in which the witnesses of the universal case are deterministic timed Büchi automata with no clock at all, so they lie in $TBA(n, K)$ for every $n$ and $K$.

Following the source, an infinite timed word is a sequence $t_1 a_1 t_2 a_2 \cdots$ of positive delays and letters, with no condition that time diverges; the [linked page](../timed-words/time-sequence.md) instead requires the time stamps to be unbounded, a convention the source does not use.

## Depends on

- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Timed language](../timed-words/timed-language.md)
- [Deterministic timed automata](../deterministic-timed-automata.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [For timed Büchi automata, determinizability and complementability are Π¹₁-hard](determinizability-for-timed-buchi-automata-is-hard.md)

## Expansion

This inference rests on the construction inside the proof of the unrestricted result, not on its statement, and that construction has no page of its own; the expansion of [the unrestricted result](determinizability-for-timed-buchi-automata-is-hard.md) writes it out: from a timed $\omega$-regular language $L$ and a fresh letter, the source builds a language $\mathcal{L}$ such that if $L$ is universal then $\mathcal{L}$ is universal, with $\mathcal{L}$ and its empty complement accepted by deterministic timed Büchi automata without any clock, and if $L$ is not universal then the complement of $\mathcal{L}$ is not timed $\omega$-regular. A page for that construction is what this result needs to rest on fully.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:[10.1007/11867340_14](https://doi.org/10.1007/11867340_14); read in arXiv:0712.1363v1 ([arXiv](https://arxiv.org/abs/0712.1363v1)), whose published numbering and text were not checked: Problems A and B after Theorem 9, with the sentence inferring their $\Pi^1_1$-hardness from that proof.
