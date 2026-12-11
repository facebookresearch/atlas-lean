# Initial affine structure and refinement for single-prime Sudoku

For a prime $p>48$ and a board width $N$ that is a positive multiple of $p^2$, the initial structure theorem assigns to any solution of the single-prime line rule an integer affine form $An+Bm+C$ not identically zero modulo $p$. The digit at a cell agrees with that form modulo $p$ wherever the form is nonzero modulo $p$. The coefficients are unique modulo $p$, and every column is nonconstant if and only if $p\nmid B$.

## Depends on

- [The single-prime Sudoku line rule](single-prime-sudoku-line-rule.md)

## Proof depends on

- [Affine invariance of Sudoku line rules](affine-invariance-of-sudoku-line-rules.md)

## Expansion

Separate the construction on a four-by-four square and its extension to the board (§4.1) from the first refinement and the induction (§4.2). The latter uses the shear and the filling $(n,m)\mapsto F(n,pm)$. Corollary 4.10 shows, under these hypotheses, that if every column of $F$ is nonconstant, the same holds for $(n,m)\mapsto F(n,pm)$.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Proposition 3.4(ii)–(iii), Theorem 4.7, Lemma 4.8, the proof of Theorem 4.9, and Corollary 4.10.
