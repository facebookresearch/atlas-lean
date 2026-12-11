# Undecidability of monotiling with a variable finite abelian factor

No algorithm decides the following problem in finite time on every input. The input is a finite abelian group $G_0$, a subset $E\subseteq G_0$, and one finite tile $F\subseteq\mathbb Z^2\times G_0$. Does there exist a set of translations $A\subseteq\mathbb Z^2\times G_0$ such that

$$
A\oplus F=\mathbb Z^2\times E?
$$

The equation means that $(a,f)\mapsto a+f$ maps $A\times F$ bijectively onto the indicated region. The finite factor varies with the input; the target is $\mathbb Z^2\times E$, not necessarily the whole ambient group.

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Quadrant domino problems reduce to Sudoku puzzles](quadrant-domino-problems-reduce-to-sudoku.md)
- [Sudoku puzzles reduce to translational monotiling](sudoku-puzzles-reduce-to-translational-monotiling.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), §1.1 (tiling equation), Theorem 1.3, and §3 immediately before Theorems 3.2 and 3.3 (deduction from Corollary 2.7 and the two reductions).
