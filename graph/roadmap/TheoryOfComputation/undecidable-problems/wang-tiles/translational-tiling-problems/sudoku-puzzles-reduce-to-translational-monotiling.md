# Sudoku puzzles reduce to translational monotiling

Given any Sudoku rule $\mathcal S$ and initial condition $\mathcal C$, one can construct in finite time a finite abelian group $G_0$, a subset $E\subseteq G_0$, and a finite set $F\subseteq\mathbb Z^2\times G_0$ such that

$$
(\mathcal S,\mathcal C)\text{ has a solution}
\quad\Longleftrightarrow\quad
A\oplus F=\mathbb Z^2\times E\text{ for some } A\subseteq\mathbb Z^2\times G_0.
$$

The output has just one tile $F$. Its translates must partition the indicated region, not necessarily the entire group.

## Depends on

- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

- [Encoding Sudoku as a weakly expressible property](encoding-sudoku-by-functional-equations.md)
- [Combining the functional equations into a single tiling equation](combining-functional-equations-into-one-tile.md)

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Theorem 3.3 and §6, especially Proposition 6.3 and Theorem 6.4.
