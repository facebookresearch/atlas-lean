# Standard bases of function spaces

For a finite index type and a semiring $R$, the $R$-module of functions from that type to $R$ has a basis indexed by the same type: the vector at $i$ takes value one at $i$ and zero at every other index.

## Idea

Reading one coordinate of a function gives the coefficient of its corresponding basis vector. Finite indexing ensures that every expansion has finite support.

## Statements

- [Coordinate vectors of a finite function space](coordinate-vectors-of-a-finite-function-space.md)

## In Mathlib

- [`Finsupp.basisSingleOne`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L118 "Finsupp.basisSingleOne"): Single-coordinate basis vectors for finitely supported functions on an arbitrary index set.
