# Initial structure theorem for p-adic Sudoku solutions

Every solution of the $p$-adic Sudoku rule, for $p > 48$ and width a positive multiple of $p^2$, agrees with the reduction modulo $p$ of a two-variable affine form at all points where that form is not divisible by $p$.

**Theorem (Greenfeld and Tao).** Let $p > 48$ be a prime and $N$ a positive multiple of $p^2$, and let $F \colon \{0, \dots, N - 1\} \times \mathbb{Z} \to (\mathbb{Z}/p\mathbb{Z})^\times$ be a solution of the [$p$-adic Sudoku rule](p-adic-sudoku-rule.md) $S_{p,N}$. Then there is a [two-variable affine form](affine-forms-modulo-a-prime.md) $(n, m) \mapsto A n + B m + C$, non-degenerate modulo $p$, such that

$$
F(n, m) = \pi_p(A n + B m + C)
$$

for every $(n, m) \in \{0, \dots, N - 1\} \times \mathbb{Z}$ with $\nu_p(A n + B m + C) = 0$. Modulo $p$ the integers $A$, $B$, $C$ are unique. Moreover, all columns of $F$ are non-constant exactly when $\pi_p(B) \ne 0$, which is to say that the form is vertically non-degenerate.

## Depends on

- [The p-adic Sudoku rule](p-adic-sudoku-rule.md)
- [Affine forms modulo a prime](affine-forms-modulo-a-prime.md)
- [The p-adic last nonzero digit and valuation](p-adic-last-digit-and-valuation.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the basic facts about affine forms modulo $p$ (Lemma 4.4, p. 15), for the affine form that describes a solution on one square of cells (Lemma 4.8, pp. 18–20) and for the affine invariance of Sudoku solutions (Proposition 3.4, p. 12).

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Theorem 4.7 (p. 18) with its proof in Section 4.1 (pp. 18–21), where the bound $p > 48$ is the largeness condition (4.3) (p. 15), in the numbering of that version. The source's statement only asks $p^2$ to divide $N$; its proof uses $N \ge p^2$ (p. 19).
