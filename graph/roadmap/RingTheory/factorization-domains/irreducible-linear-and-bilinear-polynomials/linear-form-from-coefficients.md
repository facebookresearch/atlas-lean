# The linear form attached to a coefficient family

Let $R$ be a commutative ring with identity and $I$ a set. Write $R^{(I)}$ for the $R$-module of families $c=(c_i)_{i\in I}$ with finite support. The map that forms the linear polynomial with these coefficients is the $R$-linear map

$$R^{(I)}\longrightarrow R[X_i:i\in I],\qquad c\longmapsto\sum_{i\in\operatorname{supp}(c)}c_i X_i.$$

The sum is finite even when the set of variables is infinite.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.sumSMulX](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L157 "MvPolynomial.sumSMulX").
