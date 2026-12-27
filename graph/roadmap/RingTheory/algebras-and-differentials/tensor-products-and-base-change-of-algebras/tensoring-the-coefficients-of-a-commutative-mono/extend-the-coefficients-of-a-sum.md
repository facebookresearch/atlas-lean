# Extending the coefficients of a finite monoid-algebra sum

Let $R$ be a commutative semiring, $A$ a commutative $R$-algebra, and $M$ a commutative monoid. Denote the structure map by $\iota:R\to A$, and write $[m]$ for the monomial with coefficient one at $m$.

If $a\in A$ and $p=\sum_m r_m[m]$ is a finitely supported element of $R[M]$, the canonical $A$-algebra isomorphism $\Psi:A\otimes_R R[M]\to A[M]$ satisfies

$$\Psi(a\otimes_R p)=\sum_m a\,\iota(r_m)[m].$$

Each coefficient is mapped by $\iota$ before it is multiplied by $a$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.scalarTensorEquiv_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L112 "MonoidAlgebra.scalarTensorEquiv_tmul").
