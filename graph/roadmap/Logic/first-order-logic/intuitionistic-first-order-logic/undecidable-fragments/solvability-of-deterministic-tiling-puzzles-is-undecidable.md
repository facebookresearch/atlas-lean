# Solvability of deterministic tiling puzzles is undecidable

It is undecidable whether the unique tiling of the quarter plane determined by a deterministic tiling puzzle contains a given tile.

A *deterministic tiling puzzle* is a quadruple $G = \langle T, R, E, ok \rangle$, where $T$ is a finite set of tiles, $R : T^4 \to T$ is a tiling function, and $E$ and $ok$ are different elements of $T$. It determines a unique tiling $G^\ast : \mathbb N \times \mathbb N \to T$ by

- $G^\ast(m, n) = E$ when $n = 0$ or $m = 0$;
- $G^\ast(m + 1, n + 1) = R(G^\ast(m, n + 1), G^\ast(m, n), G^\ast(m + 1, n), G^\ast(m + 2, n))$,

so every tile off the two edges is determined by one tile to its left and three tiles below. The puzzle is *solvable* when $G^\ast(m, n) = ok$ for some $m, n$.

**Lemma (Schubert, Urzyczyn and Zdanowski).** It is undecidable whether a given deterministic tiling puzzle is solvable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-accepts.md), for machine/input pairs

## Expansion

The source proves the lemma by "a routine reduction of the following problem: Does a deterministic Turing Machine accept the empty input?", in which row $n$ of the tiling corresponds to the $n$-th step of a computation. An arbitrary acceptance instance reduces to the empty-input version by hard-coding its input into a machine that first writes that input and then simulates the original machine. A good expansion adds a page for the empty-input variant and a page for the machine-to-tiling encoding, which the source only sketches.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; numbers of arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 3.1, the definition of deterministic tiling puzzles and Lemma 3.1 with its proof.
