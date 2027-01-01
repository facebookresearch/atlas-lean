# Full rank from a nonzero determinant

Let $R$ be a commutative integral domain with identity, $I$ a finite set with decidable equality, and $A$ a square matrix over $R$ with rows and columns indexed by $I$. Then

$$
\det A\ne 0\quad\Longrightarrow\quad \operatorname{rank} A=|I|.
$$

The [rank](rank.md) is the module rank of the image of $v\mapsto Av$ on $R^I$, expressed as a natural number. The hypothesis is nonvanishing, not invertibility of the determinant. For $I=\varnothing$ the determinant is $1$ and the rank is $0$.

## Sources

- Mathlib, [`Matrix.rank_of_det_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L231 "Matrix.rank_of_det_ne_zero").
