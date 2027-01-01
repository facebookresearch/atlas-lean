# The p-adic Sudoku rule

The $p$-adic Sudoku rule of width $N$ allows exactly the rows of digits that, wherever a non-degenerate affine form $an + b$ has $p$-valuation at most one, read off its last nonzero digit.

Fix a prime $p$ and a natural number $N$. The *$p$-adic Sudoku rule* $S_{p,N}$ is the [Sudoku rule](sudoku-puzzles.md) of width $N$ with digit set $(\mathbb{Z}/p\mathbb{Z})^\times$ consisting of all functions $g \colon \{0, \dots, N - 1\} \to (\mathbb{Z}/p\mathbb{Z})^\times$ for which some [one-variable affine form](affine-forms-modulo-a-prime.md) $n \mapsto an + b$, non-degenerate modulo $p$, satisfies

$$
g(n) = f_p(an + b) \quad \text{for every } n \in \{0, \dots, N - 1\} \text{ with } \nu_p(an + b) \le 1,
$$

where $f_p$ and $\nu_p$ are the [last nonzero digit and the $p$-valuation](p-adic-last-digit-and-valuation.md).

An $S_{p,N}$-Sudoku solution $F \colon \{0, \dots, N - 1\} \times \mathbb{Z} \to (\mathbb{Z}/p\mathbb{Z})^\times$ *has non-constant columns* if for every $n \in \{0, \dots, N - 1\}$ the function $m \mapsto F(n, m)$ is not constant on $\mathbb{Z}$.

## Depends on

- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [Affine forms modulo a prime](affine-forms-modulo-a-prime.md)
- [The p-adic last nonzero digit and valuation](p-adic-last-digit-and-valuation.md)

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 4.5 (p. 15), in the numbering of that version.
