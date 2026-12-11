# Single-prime structure in the decorated Sudoku construction

For a prime $p$, the single-prime rule has digit set $(\mathbb Z/p\mathbb Z)^\times$. For a nonzero $p$-adic integer $z$, let $\nu_p(z)$ be its valuation and $f_p(z)$ the residue of $z/p^{\nu_p(z)}$ modulo $p$. Set $\nu_p(0)=+\infty$ and $f_p(0)=1$. A word $g$ of width $N$ is allowed if there are integers $a,b$, not both divisible by $p$, such that $g(n)=f_p(an+b)$ at all its positions $n$ with $\nu_p(an+b)\le1$.

## Depends on

- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers.md)
- [Sudoku puzzles with a periodic initial condition](sudoku-puzzles-with-a-periodic-initial-condition.md)

## Proof depends on

None.

## Expansion

The structural results concern primes $p>48$ and widths divisible by $p^2$. The initial structure theorem describes a solution modulo $p$ away from the zero set of an affine form. The near-classification recovers, for a solution with every column nonconstant, coefficients $A,B,C\in\mathbb Z_p$ with $B$ a unit. At every cell $(n,m)$ with $An+Bm+C\ne0$, its digit is $f_p(An+Bm+C)$. A breakdown should distinguish the initial affine form from this description over the $p$-adic integers, which does not prescribe a digit on its zero set.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definitions 4.1, 4.3 and 4.5, Theorems 4.6(ii) and 4.7, and Remark 4.11.
