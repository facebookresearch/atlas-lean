# The rank of a matrix is the largest order of a nonzero minor

Let $A$ be a nonzero $m \times n$ matrix with real or complex entries. A minor of order $k$ of $A$ is the determinant of a $k \times k$ submatrix obtained by taking $k$ rows and $k$ columns of $A$. Then the rank of $A$, the dimension of its column space, equals the largest integer $k$ such that $A$ has a nonzero minor of order $k$. In particular, if $k > \operatorname{rank} A$ then every minor of order $k$ of $A$ is zero.

## Depends on

- [Leibniz formula for the determinant](../../determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [A matrix of rank k has an invertible k × k submatrix](exists-is-unit-det-submatrix-of-rank-eq.md)

## Proof outline

If $k > \operatorname{rank} A$, any $k$ columns of $A$ are linearly dependent, so every $k \times k$ submatrix has dependent columns and zero determinant. Conversely, the $k \times k$ submatrix with $k = \operatorname{rank} A$ taken from the pivot rows and pivot columns is invertible, so its determinant is nonzero.

## Sources

- Sergei Treil, *Linear Algebra Done Wrong*, version of 4 September 2017, Chapter 3, §6, Theorem 6.1 with its proof, p. 96. <https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf>
