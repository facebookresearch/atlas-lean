# Irreducibility of a homogeneous linear form

Let $R$ be a commutative integral domain and $c=(c_i)_{i\in I}$ a finitely supported family in $R$. Suppose that at least one $c_i$ is nonzero and that every $r\in R$ dividing all the $c_i$ is a unit. Then the polynomial

$$\sum_{i\in\operatorname{supp}(c)}c_iX_i$$

is irreducible in $R[X_i:i\in I]$. Nonempty support suffices; the hypothesis does not require two different nonzero coefficients.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.irreducible_sumSMulX](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L172 "MvPolynomial.irreducible_sumSMulX").
