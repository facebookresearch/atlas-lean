# Recovering a monomial with a pure tensor as its coefficient

Let $R,S,A,B$ be commutative semirings. Give $S,A,B$ the structure of $R$-algebras and $A$ the structure of an $S$-algebra, with $R\to S\to A$ equal to the given map $R\to A$. Let $M$ be a commutative monoid.

Let $\Phi:A\otimes_R B[M]\to(A\otimes_R B)[M]$ be the canonical $S$-algebra isomorphism. Write $c[m]$ for the monomial supported at $m$ with coefficient $c$ (zero when $c=0$). For $a\in A$, $b\in B$ and $m\in M$, its inverse is given on this monomial by

$$\Phi^{-1}\!\left((a\otimes_R b)[m]\right)=a\otimes_R\bigl(b[m]\bigr).$$

The coefficient in this formula is a pure tensor; it does not require every element of $A\otimes_R B$ to be one.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.rTensorEquiv_symm_singleAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L85 "MonoidAlgebra.rTensorEquiv_symm_singleAlgEquiv").
