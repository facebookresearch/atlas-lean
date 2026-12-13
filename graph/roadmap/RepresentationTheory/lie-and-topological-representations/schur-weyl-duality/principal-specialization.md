# Principal specialization of a Schur polynomial

Let $\lambda$ be a partition with at most $N$ parts and pad it with zeros to length $N$. For an indeterminate $z$, the specialization at the geometric progression $1,z,\ldots,z^{N-1}$ is

$$
s_\lambda(1,z,\ldots,z^{N-1})=
\prod_{1\le i<j\le N}\frac{z^{\lambda_i-i}-z^{\lambda_j-j}}{z^{-i}-z^{-j}}.
$$

At $N$ arguments all equal to $1$, its value is

$$
s_\lambda(1,\ldots,1)=\prod_{1\le i<j\le N}\frac{\lambda_i-\lambda_j+j-i}{j-i}.
$$

## Depends on

- [Young's lattice](../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md)
- [The Schur polynomial as a quotient of alternants](schur-polynomial.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.21, Proposition 5.21.2 and its proof, p. 132. (not read; unverified)
- For the determinant identity used in the proof (columns in increasing powers rather than decreasing powers), the mathlib Community, [`Matrix.det_vandermonde`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L220 "Matrix.det_vandermonde"), Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
