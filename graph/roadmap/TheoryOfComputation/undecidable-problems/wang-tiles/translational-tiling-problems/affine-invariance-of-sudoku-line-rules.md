# Affine invariance of Sudoku line rules

Let $\mathcal S\subseteq\Sigma^{I_N}$ be a Sudoku rule, where $N$ is a natural number, $I_N=\{n\in\mathbb Z:0\le n<N\}$ and $\Sigma$ is a nonempty finite set. Suppose $F:I_N\times\mathbb Z\to\Sigma$ satisfies the rule on every nonvertical integer-slope line. For all integers $a,b,c$, the filling

$$
(n,m)\longmapsto F(n,an+bm+c)
$$

also satisfies $\mathcal S$. In particular the shear $(n,m)\mapsto F(n,m+Dn+E)$ preserves the line rule for all integers $D,E$. The statement concerns the line rule alone, without imposing a column initial condition.

## Depends on

- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)

## Proof depends on

None.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Proposition 3.4, in particular part (ii).
