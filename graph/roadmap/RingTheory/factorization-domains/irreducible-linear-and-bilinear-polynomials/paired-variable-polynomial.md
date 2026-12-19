# The polynomial formed from paired variables

Let $R$ be a commutative ring with identity, $I$ a set, and $R^{(I)}$ its module of finitely supported families of coefficients. Take two disjoint copies of $I$ as variable labels, writing their variables as $X_i$ and $Y_i$. The paired-variable construction is the $R$-linear map

$$R^{(I)}\longrightarrow R[X_i,Y_i:i\in I],\qquad c\longmapsto\sum_{i\in\operatorname{supp}(c)}c_iX_iY_i.$$

The map is linear in the coefficients $c_i$; each displayed product uses variables with the same index from the two different copies.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.sumSMulXSMulY](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L196 "MvPolynomial.sumSMulXSMulY").
