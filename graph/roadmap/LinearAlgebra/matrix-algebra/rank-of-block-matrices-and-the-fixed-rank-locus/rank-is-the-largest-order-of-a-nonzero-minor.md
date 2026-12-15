# The rank of a matrix is the largest order of a nonzero minor

Let $K$ be a field and let $A$ be a matrix over $K$ with finitely many rows and finitely many columns. A minor of order $k$ of $A$ is the determinant of the $k \times k$ matrix $(A_{r_i c_j})_{i,j=1}^{k}$, for $k$ distinct rows $r_1, \dots, r_k$ and $k$ distinct columns $c_1, \dots, c_k$ of $A$. Then the rank of $A$, the dimension of its column space, is the greatest natural number $k$ such that $A$ has a nonzero minor of order $k$. The order $k = 0$ always qualifies, since the empty minor has determinant $1$, so for the zero matrix this greatest number is $0$. In particular, every minor of $A$ of order greater than $\operatorname{rank} A$ is zero.

## Proof outline

If $k > \operatorname{rank} A$, any $k$ columns of $A$ are linearly dependent, so every $k \times k$ submatrix has dependent columns and zero determinant. Conversely, the $k \times k$ submatrix with $k = \operatorname{rank} A$ taken from the pivot rows and pivot columns is invertible, so its determinant is nonzero.

## Sources

- Sergei Treil, *Linear Algebra Done Wrong*, version of 4 September 2017, Chapter 3, §6, Theorem 6.1 with its proof, p. 96, for a nonzero matrix; Chapter 1, §1, p. 2, notes that everything in Chapters 1–3 works over a general field. The case of the zero matrix is derived here. <https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf>
