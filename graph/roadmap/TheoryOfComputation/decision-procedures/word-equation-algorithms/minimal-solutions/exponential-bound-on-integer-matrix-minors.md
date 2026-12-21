# Exponential bound on integer matrix minors from the entry sum

Let $m\ge 0$ and $r\ge 1$ be integers and let $A=(a_{ij})\in\mathbb{Z}^{m\times r}$. Set

$$
c=\sum_{i=1}^m\sum_{j=1}^r |a_{ij}|,
$$

with empty sums equal to zero. For every integer $k$ with $0\le k\le\min(m,r)$, let $N$ be any submatrix obtained by selecting $k$ distinct rows and $k$ distinct columns of $A$ in their original order. Then

$$
|\det N|\le \exp(c/e),
$$

where $e=\exp(1)$ and the determinant for $k=0$ is $1$.

## Depends on

None.

## Proof depends on

- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; Section 8, proof of Lemma 36, determinant estimate for square submatrices of the coefficient matrix.
