# Changing coefficients in a monoid algebra by a tensor product

Let $R,S,A,B$ be commutative semirings. Give $S,A,B$ the structure of $R$-algebras and $A$ the structure of an $S$-algebra, with $R\to S\to A$ equal to the given map $R\to A$. Let $M$ be a commutative monoid.

There is a canonical $S$-algebra isomorphism

$$\Phi:A\otimes_R B[M]\;\xrightarrow{\ \sim\ }\;(A\otimes_R B)[M].$$

Here $B[M]$ consists of finite formal sums indexed by $M$, with multiplication induced by the monoid product. On the right, the index monoid is still $M$; only the coefficient semiring has changed. The $S$-algebra structures on both sides come from $S\to A$. There is no assumption that $M$ is finite or that the coefficient maps are injective.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (26.12), p. 159, for the basis symbols and their multiplication in the group algebra of a totally ordered abelian group over a field. The example is not a base-change theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.rTensorEquivAlgEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L64 "MonoidAlgebra.rTensorEquivAlgEquiv").
