# A coordinate vector selects a matrix column

Let $R$ be a unital semiring whose multiplication need not be associative or commutative. Let $I$ be any set and $J$ a finite set with decidable equality. Let $A$ be a matrix over $R$ with rows indexed by $I$ and columns indexed by $J$.

For $j\in J$, let $e_j:J\to R$ have value $1$ at $j$ and $0$ at every other index. Then $Ae_j$ is column $j$ of $A$. That is, for every $i\in I$,

$$
(Ae_j)_i=\sum_{k\in J} A_{ik}\,e_j(k)=A_{ij}.
$$

## Sources

Mathlib, [`Matrix.mulVec_single_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L871-L873 "Matrix.mulVec_single_one"), with [the semiring assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Defs.lean#L116-L126), [the coordinate vector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Notation/Pi/Basic.lean#L25-L37), [the matrix-vector product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L719-L720), [the dot product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L76-L77) and [the entries of a column](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Defs.lean#L646-L649).
