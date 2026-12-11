# Undecidable vertex prediction on a fixed periodic background

There exists a single periodic chip configuration $P$ on the six-neighbor lattice $\mathbb Z^3$ for which no algorithm decides the following question: given only a finite list of extra chips and their positions, does the origin topple at least once after those chips are added to $P$? Both the periods and all chip counts in the period box are fixed before the list is given.

## Proof sketch

Use Cairns's alarm circuit for a universal Turing machine. The machine fixes the repeated wiring. Varying the list of extra chips varies its initial tape, so a decision procedure for this one background would decide whether the universal machine halts on its input.

## Depends on

- [Finite data for a periodic-plus-finite sandpile](periodic-plus-finite-sandpile.md)
- [Vertex prediction](vertex-prediction.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reducing machine halting to a toppling at the origin](halting-reduces-to-origin-toppling.md)
- [A fixed single-tape machine with undecidable halting set](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- H. Cairns, [Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three](https://doi.org/10.1137/16M1091964), *SIAM Journal on Discrete Mathematics* 32 (2018), 2636–2666; [arXiv:1508.00161v2](https://arxiv.org/abs/1508.00161v2), last paragraph of §3.2.5 (fixed arrangement, variable finite input) and §4, proof of Theorem 2 (vertex prediction).
