# Determinant of a two-by-two matrix

Let $R$ be a commutative ring and let $A$ be a square matrix over $R$ with rows and columns indexed by $0,1$. Its [determinant](leibniz-formula/det-apply.md) is

$$
\det A=A_{00}A_{11}-A_{01}A_{10}.
$$

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Matrix.det_fin_two`, lines 833–838](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L833-L838), with [the commutative ring assumption, lines 44–47](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L44-L47).
