# Irreducibility of a sum of paired-variable products

Let $R$ be a commutative integral domain. Take two disjoint families of indeterminates $(X_i)_{i\in I}$ and $(Y_i)_{i\in I}$, and a finitely supported family $(c_i)_{i\in I}$ in $R$. Suppose at least two distinct indices have nonzero coefficients and every common divisor in $R$ of all the $c_i$ is a unit. Then

$$\sum_{i\in\operatorname{supp}(c)}c_iX_iY_i\quad\text{is irreducible in }R[X_i,Y_i:i\in I].$$

This statement uses two copies of the variable set, not the specialization $Y_i=X_i$.

## Sources

- The four-variable complex case $xy-zw$ is posed as an exercise in the [University of Michigan determinant handout](https://public.websites.umich.edu/~brgould/det.pdf), PDF of 17 February 2018, opening problem and its solution, p. 1. The handout does not state the criterion for arbitrary integral domains and coefficient families; that statement is from the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.irreducible_sumSMulXSMulY](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L203 "MvPolynomial.irreducible_sumSMulXSMulY").
