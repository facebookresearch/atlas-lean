# Bläser: a 5/2·n² lower bound for the rank of matrix multiplication

Bläser proved that the bilinear complexity of multiplying n by n matrices is at least five halves of n squared minus 3n over every field.

**Theorem (Bläser, 1999).** Let $F$ be any field and let $\langle n, n, n \rangle$ be the matrix multiplication tensor. Its tensor rank over $F$ (the bilinear complexity of computing $XY$ for $X, Y \in F^{n \times n}$) satisfies $R(\langle n, n, n \rangle) \ge \tfrac{5}{2} n^2 - 3n$.

## Expansion

The proof uses the substitution method: from an optimal bilinear algorithm one removes multiplications by restricting the input to subspaces where some bilinear products become linear, each restriction lowering the rank by one while reducing the tensor to a smaller structured tensor. Bläser combines this with a lower bound for the rank of the tensor of multiplication in a division-free setting and a careful analysis of the sum of the format and a quotient algebra, gaining $n^2/2$ beyond the $2n^2$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Tensor rank and bilinear algorithms for matrix multiplication.
- The substitution method for lower bounds on tensor rank.

## Depends on

- [Circuit size and tensor rank give the same square exponent](../matrix-multiplication-exponent/square-operation-rank-bridge.md)

## Proof depends on

- [Circuit size and tensor rank give the same square exponent](../matrix-multiplication-exponent/square-operation-rank-bridge.md)

## Sources

- M. Bläser, "A 5/2 n²-lower bound for the rank of n×n-matrix multiplication over arbitrary fields", 40th Annual Symposium on Foundations of Computer Science (FOCS 1999), 45–50, [doi:10.1109/SFFCS.1999.814576](https://doi.org/10.1109/SFFCS.1999.814576) (main theorem, stated in the abstract and Section 1).
