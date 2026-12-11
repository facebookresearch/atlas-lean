# Sudoku puzzles with a periodic initial condition

Let $N$ be a natural number, $I_N=\{n\in\mathbb Z:0\le n<N\}$, and $\Sigma$ a nonempty finite digit set. A Sudoku rule is a set $\mathcal S\subseteq\Sigma^{I_N}$ of allowed words. The board is the strip $I_N\times\mathbb Z$. For an integer $q\ge1$, an initial condition of period $q$ is a relation $\mathcal C\subseteq(\mathbb Z/q\mathbb Z)\times\Sigma$.

The puzzle $(\mathcal S,\mathcal C)$ is **solvable** if there is a function $F:I_N\times\mathbb Z\to\Sigma$ satisfying both requirements:

- For every slope $j\in\mathbb Z$ and intercept $i\in\mathbb Z$, the word $n\mapsto F(n,jn+i)$ belongs to $\mathcal S$.
- For each column $n\in I_N$ there is a permutation $\sigma_n$ of $\mathbb Z/q\mathbb Z$ such that $(\sigma_n(m\bmod q),F(n,m))\in\mathcal C$ for every $m\in\mathbb Z$.

## Depends on

- [Permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

None.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), §1.5 (natural numbers start at zero) and Definition 3.1.
