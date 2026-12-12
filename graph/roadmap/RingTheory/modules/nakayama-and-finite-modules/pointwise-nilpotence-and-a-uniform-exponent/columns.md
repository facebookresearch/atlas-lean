# Testing matrix nilpotence one column at a time

Let $R$ be a commutative semiring with identity, let $I$ be a finite index set with decidable equality, and let $A$ be a square matrix over $R$ with rows and columns indexed by $I$. The set $I$ may be empty.

There is a natural number $N$ with $A^N=0$ if and only if for every $j\in I$ there is a natural number $n_j$ such that $(A^{n_j})_{ij}=0$ for every $i\in I$. One power must kill the whole selected column; a different column may use a different exponent.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Matrix.isNilpotent_iff_forall_col](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Nilpotent.lean#L61 "Matrix.isNilpotent_iff_forall_col").
