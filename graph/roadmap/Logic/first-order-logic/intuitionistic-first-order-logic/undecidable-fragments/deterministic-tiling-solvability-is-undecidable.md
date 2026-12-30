# Solvability of deterministic tiling puzzles is undecidable

It is undecidable whether a given [deterministic tiling puzzle](deterministic-tiling-puzzle.md) $G = \langle T, R, E, \mathit{ok}\rangle$ is solvable, that is, whether $\mathit{ok}$ occurs in its tiling $G^\ast$: the predicate on $\mathbb N$ that holds of $n$ exactly when $n$ codes a solvable puzzle is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page takes tiles to be natural numbers, so that a puzzle is given by a list of its tiles, the table of $R$ and the tiles $E$ and $\mathit{ok}$, and assumes that puzzles given in this way are coded by natural numbers through a coding computable in both directions: the code of a puzzle is computable from the puzzle, and from a number one can compute whether it codes a puzzle and, if it does, the puzzle.

## Depends on

- [Deterministic tiling puzzles](deterministic-tiling-puzzle.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds:

1. A page stating that it is undecidable whether a Turing machine of the model of [Halting reduces to tiling with an eventually constant left column](halting-reduces-to-tiling-with-an-eventually-constant-left-column.md) halts on the blank tape. The Expansion of [Tiling with an eventually constant left column is $\Sigma^0_1$-hard](tiling-with-an-eventually-constant-left-column-is-sigma-0-1-hard.md) asks for the stronger $\Sigma^0_1$-hardness of the same set. [Halting on the empty word is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word-is-undecidable.md) and [Halting of Turing machines with a left-end marker from the empty tape is undecidable](../../../temporal-logic/interval-temporal-logics/halting-from-the-empty-tape-is-undecidable.md) state the same undecidability for other machine models with a left end marker.
2. A definition page for the puzzle $G_M$ of such a machine $M$, following the reduction of Lemma 3.1 and the analogous encoding of branching machines in Section 3.2, with the effectiveness of $M \mapsto G_M$.
3. A page stating that $G_M$ is solvable exactly when $M$ halts on the blank tape.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Lemma 3.1 and its proof (p. 8), with the technique the source credits at the start of Section 3 (p. 7) and the analogous encoding of branching machines in Section 3.2, Lemma 3.4 and its proof (p. 9), of arXiv:1610.02675v3. The source fixes no coding of puzzles; the coding is an assumption of this page.
