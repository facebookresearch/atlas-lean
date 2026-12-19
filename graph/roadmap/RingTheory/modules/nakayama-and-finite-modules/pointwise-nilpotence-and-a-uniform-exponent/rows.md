# Testing matrix nilpotence one row at a time

Let $R$ be a commutative semiring with identity, let $I$ be a finite index set with decidable equality, and let $A$ be a square matrix over $R$ with rows and columns indexed by $I$. The set $I$ may be empty.

There is a natural number $N$ with $A^N=0$ if and only if for every $i\in I$ there is a natural number $n_i$ such that $(A^{n_i})_{ij}=0$ for every $j\in I$. The index $i$ selects a row of a power of the whole matrix, and the exponent may vary from row to row.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Matrix.isNilpotent_iff_forall_row](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Nilpotent.lean#L51 "Matrix.isNilpotent_iff_forall_row").
