# Encoding Sudoku as a weakly expressible property

From a Sudoku rule $\mathcal S$ and initial condition $\mathcal C$, one can generate in finite time a finite abelian group $H$ and a weakly expressible property $P$ of functions

$$
\alpha:\mathbb Z^2\times(\mathbb Z/2\mathbb Z)\longrightarrow H
$$

such that the puzzle $(\mathcal S,\mathcal C)$ is solvable if and only if $P$ is satisfiable. The system of functional equations witnessing weak expressibility can itself be generated in finite time from $\mathcal S$ and $\mathcal C$.

## Depends on

- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)
- [Weak expressibility by functional equations with subsets](weak-expressibility-by-functional-equations.md)

## Proof depends on

- [Programming the line and column constraints](programming-sudoku-constraints.md)

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Theorem 6.4 and its proof in §6.2.
