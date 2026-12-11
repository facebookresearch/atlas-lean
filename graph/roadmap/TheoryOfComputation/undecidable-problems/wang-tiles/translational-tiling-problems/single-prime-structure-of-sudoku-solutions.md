# Single-prime structure in the decorated Sudoku construction

The one-prime structure results concern fillings satisfying the single-prime Sudoku line rule for a prime $p>48$ and a width $N$ that is a positive multiple of $p^2$. The initial structure theorem gives an integer affine form $L(n,m)$: at each cell where $L(n,m)\not\equiv0\pmod p$, the digit is the residue of $L(n,m)$ modulo $p$. At each finite precision $r$, the intermediate structure theorem gives an integer affine form for a solution with every column nonconstant; its coefficients can depend on $r$.

## Depends on

- [The single-prime Sudoku line rule](single-prime-sudoku-line-rule.md)
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers.md)

## Proof depends on

- [Initial affine structure and refinement for single-prime Sudoku](initial-affine-structure-and-refinement-for-sudoku.md)
- [Finite-precision affine structure of single-prime Sudoku solutions](finite-precision-affine-structure-of-sudoku-solutions.md)
- [Compactness of the p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-pontryagin-duals/groups-over-the-p-adic-numbers/compactness-of-the-p-adic-integers.md)

## Expansion

In the proof of Theorem 4.6(ii), compactness gives a convergent subsequence of the triples of coefficients. Its limit $A,B,C\in\mathbb Z_p$ has $B$ a unit, and at every cell $(n,m)$ with $An+Bm+C\ne0$ the digit is $f_p(An+Bm+C)$. The conclusion does not prescribe the digit on the zero set. The limiting argument in §4.3 passes from the finite-precision descriptions to this one description over the $p$-adic integers.

## Sources

- Rachel Greenfeld and Terence Tao, [*Undecidability of translational monotilings*](https://doi.org/10.4171/JEMS/1673), *Journal of the European Mathematical Society*, published online 2025. [arXiv:2309.09504v2](https://arxiv.org/abs/2309.09504v2), Definitions 4.1 and 4.5, Theorems 4.6(ii), 4.7 and 4.9, §4.3 and Remark 4.11.
