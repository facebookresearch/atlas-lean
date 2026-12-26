# A pure tensor with a monoid-algebra sum

Let $R,S,A,B$ be commutative semirings. Give $S,A,B$ the structure of $R$-algebras and $A$ the structure of an $S$-algebra, with $R\to S\to A$ equal to the given map $R\to A$. Let $M$ be a commutative monoid.

Write $[m]$ for the basis symbol indexed by $m\in M$. For $a\in A$ and a finite sum $p=\sum_m b_m[m]\in B[M]$, the canonical $S$-algebra isomorphism $\Phi:A\otimes_R B[M]\to(A\otimes_R B)[M]$ satisfies

$$\Phi(a\otimes_R p)=\sum_m (a\otimes_R b_m)[m].$$

Equivalently, first send each coefficient $b_m$ to $1\otimes_R b_m$ and then let $a$ act on the left tensor factor of every coefficient. No finiteness assumption on the entire monoid is needed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.rTensorEquiv_tmulAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L79 "MonoidAlgebra.rTensorEquiv_tmulAlgEquiv").
