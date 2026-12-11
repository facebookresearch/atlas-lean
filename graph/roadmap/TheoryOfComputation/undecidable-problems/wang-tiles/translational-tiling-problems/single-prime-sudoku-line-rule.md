# The single-prime Sudoku line rule

Let $p$ be a prime and $N$ a natural number. Write $I_N=\{n\in\mathbb Z:0\le n<N\}$. For a nonzero $p$-adic integer $z$, let $\nu_p(z)$ be its valuation and $f_p(z)$ the residue of $z/p^{\nu_p(z)}$ modulo $p$. Set $\nu_p(0)=+\infty$ and $f_p(0)=1$.

A word $g:I_N\to(\mathbb Z/p\mathbb Z)^\times$ belongs to the rule $\mathcal S_{p,N}$ if there exist integers $a,b$, not both divisible by $p$, such that

$$
g(n)=f_p(an+b)\quad\text{for every }n\in I_N\text{ with }\nu_p(an+b)\le1.
$$

A filling $F:I_N\times\mathbb Z\to(\mathbb Z/p\mathbb Z)^\times$ satisfies this rule when each of its nonvertical integer-slope line words belongs to $\mathcal S_{p,N}$. It has **nonconstant columns** when $m\mapsto F(n,m)$ is nonconstant for every $n\in I_N$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers.md)
- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)

## Proof depends on

None.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definitions 3.1, 4.1, 4.3(i) and 4.5.
