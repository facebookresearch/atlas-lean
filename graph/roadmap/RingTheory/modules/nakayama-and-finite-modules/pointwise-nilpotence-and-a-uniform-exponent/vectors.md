# Testing matrix nilpotence on each vector

Let $R$ be a commutative semiring with identity, let $I$ be a finite index set with decidable equality, and let $A$ be a square matrix over $R$ with rows and columns indexed by $I$. The set $I$ may be empty.

Some power of $A$ is the zero matrix if and only if for every column vector $v\in R^I$ there is a natural number $n$ such that $A^n v=0$. The exponent in the vector test may depend on $v$; the zero matrix power on the other side has one exponent for every vector.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Matrix.isNilpotent_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Nilpotent.lean#L46 "Matrix.isNilpotent_iff").
