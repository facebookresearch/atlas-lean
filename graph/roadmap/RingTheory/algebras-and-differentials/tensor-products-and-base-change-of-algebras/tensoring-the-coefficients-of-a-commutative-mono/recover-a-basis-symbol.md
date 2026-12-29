# Recovering a single term after extending scalars

Let $R$ be a commutative semiring, $A$ a commutative $R$-algebra, and $M$ a commutative monoid. For $m\in M$ write $[m]_R\in R[M]$ for the symbol with coefficient $1_R$ at $m$. Write $a[m]_A\in A[M]$ for the same label with coefficient $a\in A$.

The inverse of the canonical $A$-algebra isomorphism $\Psi:A\otimes_R R[M]\to A[M]$ satisfies

$$\Psi^{-1}\bigl(a[m]_A\bigr)=a\otimes_R [m]_R.$$

The original monoid-algebra term on the right has coefficient one, not a chosen preimage of $a$ in $R$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.scalarTensorEquiv_symm_single](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L117 "MonoidAlgebra.scalarTensorEquiv_symm_single").
