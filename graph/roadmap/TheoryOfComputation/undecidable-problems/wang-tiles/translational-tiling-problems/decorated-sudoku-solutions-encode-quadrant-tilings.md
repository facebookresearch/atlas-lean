# Decorated Sudoku solutions with non-constant columns encode quadrant tilings

A quadrant tiling instance has a solution exactly when its decorated $p_1 \times p_2$-adic Sudoku rule has a solution whose two $p$-adic components both have non-constant columns.

**Proposition (Greenfeld and Tao).** Let $p_1 \ne p_2$ be primes larger than $48$, let $N = p_1^2 p_2^2$, and let $R = (W, R_1, R_2)$ be a domino set, that is, a [quadrant tiling instance](../quadrant-tiling/quadrant-tiling-problem.md) with nonempty tile set $W$. Then $R$ has a solution, a map $\tau \colon \mathbb{N} \times \mathbb{N} \to W$ with all horizontal pairs in $R_1$ and all vertical pairs in $R_2$, if and only if the [decorated $p_1 \times p_2$-adic Sudoku rule](decorated-p1-p2-adic-sudoku-rules.md) $S^R$ has a [Sudoku solution](sudoku-puzzles.md) $F = (F_1, F_2, w)$ whose two components $F_1$, $F_2$ have only non-constant columns, that is, $m \mapsto F_l(n, m)$ is not constant for every $n \in \{0, \dots, N - 1\}$ and $l = 1, 2$.

## Depends on

- [The quadrant tiling problem](../quadrant-tiling/quadrant-tiling-problem.md)
- [Decorated p₁ × p₂-adic Sudoku rules](decorated-p1-p2-adic-sudoku-rules.md)
- [Sudoku puzzles on an infinite strip](sudoku-puzzles.md)

## Proof depends on

- [The p-adic components of a decorated Sudoku solution are p-adic Sudoku solutions](components-of-decorated-sudoku-solutions.md)
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Expansion

A good expansion links pages for the near-classification of the $p$-adic Sudoku solutions with non-constant columns by $p$-adic affine forms, in the form of Remark 4.11 (Theorem 4.6 (ii), pp. 15–16, proved in Sections 4.1–4.3, pp. 18–27, and Remark 4.11, p. 26); for the affine invariance of Sudoku solutions (Proposition 3.4, p. 12); for the extrapolation of a one-variable affine form from its values modulo $p$ at two integers that differ modulo $p$ (Lemma 4.4 (iii), p. 15); for the multiplicativity and almost periodicity of the last nonzero digit and the valuation (the identities (4.1) and (4.2), p. 14); and for the equivalence between solvability of a domino problem on $\mathbb{N}^2$ and on every rectangle $\{0, \dots, r_1\} \times \{0, \dots, r_2\}$ (Lemma 2.5, p. 9).

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Proposition 5.2 (p. 28) with its proof (pp. 28–32), the largeness condition (4.3) (p. 15) and domino sets and the domino problem on $\mathbb{N}^2$ (Definitions 2.1 and 2.2, pp. 7–8), in the numbering of that version.
