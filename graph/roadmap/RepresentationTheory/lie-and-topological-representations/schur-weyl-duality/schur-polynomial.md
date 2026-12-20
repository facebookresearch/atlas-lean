# The Schur polynomial as a quotient of alternants

Let $R$ be a commutative ring and $N$ a natural number. Let $\lambda$ be a partition with at most $N$ parts, extended by zeros to $(\lambda_1,\ldots,\lambda_N)$. For indeterminates $x_1,\ldots,x_N$ in $R[x_1,\ldots,x_N]$ put

$$
D_\lambda(x)=\det\bigl(x_i^{\lambda_j+N-j}\bigr)_{1\le i,j\le N}.
$$

The **Schur polynomial** $s_\lambda(x_1,\ldots,x_N)$ is the polynomial quotient $D_\lambda(x)/D_0(x)$, where $D_0$ uses all zero parts. Explicitly, it is a polynomial $s_\lambda\in R[x_1,\ldots,x_N]$ satisfying $D_0s_\lambda=D_\lambda$. The quotient is taken in the polynomial ring before the variables are evaluated.

## Expansion

Statement prerequisites:

- [Young's lattice](../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.21, definition preceding Proposition 5.21.1, p. 131.
