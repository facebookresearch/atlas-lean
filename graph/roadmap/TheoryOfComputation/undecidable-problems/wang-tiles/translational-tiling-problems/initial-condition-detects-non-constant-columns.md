# An initial condition of period p₁p₂ detects non-constant columns

For the decorated $p_1 \times p_2$-adic Sudoku rule, one explicit initial condition of period $p_1 p_2$ is obeyed by a solution exactly when both of its $p$-adic components have non-constant columns.

**Lemma (Greenfeld and Tao).** Let $p_1 \ne p_2$ be primes larger than $48$, let $N = p_1^2 p_2^2$ and $q = p_1 p_2$, and let $R = (W, R_1, R_2)$ be a domino set, with the [decorated $p_1 \times p_2$-adic Sudoku rule](decorated-p1-p2-adic-sudoku-rules.md) $S^R$ and its digit set $\Sigma = (\mathbb{Z}/p_1\mathbb{Z})^\times \times (\mathbb{Z}/p_2\mathbb{Z})^\times \times W$. Let $C \subseteq (\mathbb{Z}/q\mathbb{Z}) \times \Sigma$ be the [initial condition](sudoku-puzzles.md) of period $q$ consisting of the $(c, (b_1, b_2, w))$ such that $c$ is not a unit of $\mathbb{Z}/q\mathbb{Z}$, or $b_1$ and $b_2$ are the reductions of $c$ modulo $p_1$ and modulo $p_2$. Then an $S^R$-Sudoku solution $F = (F_1, F_2, w)$ obeys $C$ exactly when both $F_1$ and $F_2$ have non-constant columns.

## Depends on

- [Decorated p₁ × p₂-adic Sudoku rules](decorated-p1-p2-adic-sudoku-rules.md)
- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)
- [The p-adic Sudoku rule](p-adic-sudoku-rule.md)

## Proof depends on

- [The p-adic components of a decorated Sudoku solution are p-adic Sudoku solutions](components-of-decorated-sudoku-solutions.md)
- [Initial structure theorem for p-adic Sudoku solutions](initial-structure-of-p-adic-sudoku-solutions.md)
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: the initial condition after the proof of Proposition 5.2 and the proof of its equivalence with the non-constant columns condition (pp. 32–33), in the numbering of that version.
