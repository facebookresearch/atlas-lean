# A cofactor formula when other column sums vanish

Let $M$ be a square matrix over a commutative ring with rows and columns numbered from $0$ to a natural number $n$. Fix a column $j$ and suppose that every other column sums to zero. For any row $i$, the determinant of $M$ equals $(-1)^{i+j}$ times the sum of column $j$ times the determinant of the submatrix obtained by deleting row $i$ and column $j$.

## Idea

Replace the chosen row by the sum of all rows. This preserves the determinant and leaves at most one nonzero entry in that row, so its cofactor expansion has just one term.

## Statements

- [Recovering the determinant from one column sum](recovering-the-determinant-from-one-column-sum.md)
