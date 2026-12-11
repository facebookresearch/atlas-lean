# Extending scalars from the base semiring of a monoid algebra

Let $R$ be a commutative semiring, $A$ a commutative $R$-algebra, and $M$ a commutative monoid.

Extending the coefficients of the monoid algebra $R[M]$ along the structure map $R\to A$ gives a canonical $A$-algebra isomorphism

$$\Psi:A\otimes_R R[M]\;\xrightarrow{\ \sim\ }\;A[M].$$

On the left $A$ acts through the first tensor factor; on the right it acts on the coefficients. Both monoid algebras consist of finitely supported coefficient families, even when $M$ is infinite. No embedding of $R$ into $A$ is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MonoidAlgebra.scalarTensorEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/MonoidAlgebra.lean#L108 "MonoidAlgebra.scalarTensorEquiv").
