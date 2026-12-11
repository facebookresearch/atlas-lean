# Undecidability of synchronization for eight two-state transition matrices

Let $\mathbb K=(K,+,\cdot,0,1)$ be a semiring such that the semigroup $(\{a,b\}^*,\cdot)$ of binary words under concatenation embeds in the multiplicative monoid $(K,\cdot,1)$. Then $\mathbb K$-synchronizability is undecidable even for deterministic weighted automata with two states over an alphabet of eight letters.

In matrix terms, the input consists of eight $2\times2$ transition matrices over $\mathbb K$, each with exactly one nonzero entry in each row. The question is whether some nonempty product, with repetitions allowed, has both entries of one column equal and nonzero and both entries of the other column zero. In Iván’s reduction the nonzero weights are given by nonempty words in the embedded binary alphabet.

## Depends on

- [Embedding binary words in the multiplication of a semiring](binary-word-semigroup-embedding.md)
- [Weighted automata over a semiring](../weighted-automata-over-a-semiring.md)
- [Synchronizing matrices over a semiring](synchronizing-matrices-over-a-semiring.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The fixed-last-tile Post correspondence problem is undecidable for seven pairs](seven-pair-fixed-last-correspondence-is-undecidable.md)
- [From a fixed last tile to a synchronizable matrix set](fixed-last-tile-matrix-reduction.md)
- [Decidability transfers along mapping reductions](../../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Iván, [“Synchronizing weighted automata”](https://doi.org/10.4204/EPTCS.151.21), AFL 2014, *EPTCS* 151, pp. 301–313, §4.2, Proposition 5 (pp. 306–307); §3 for deterministic weighted automata (p. 303) and Definition 1 for nonempty synchronizing products (p. 304).
