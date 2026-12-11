# Bounding coefficient minors in the presence of positivity constraints

Let $A=(a_{ij})$ be an $m\times r$ integer matrix with $r\ge 1$, let $I_r$ be the $r\times r$ identity matrix, and put $c=\sum_{i=1}^m\sum_{j=1}^r |a_{ij}|$. For every square submatrix $N$ of the matrix obtained by placing $I_r$ below $A$,

$$
|\det N|\le e^{c/e}.
$$

In particular, the exponent uses the entries of $A$ alone. This is the estimate for the coefficient matrix of the equations and the positivity inequalities in Jeż's proof of Lemma 36.

## Depends on

None.

## Proof depends on

- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md)
- [Arithmetic–geometric mean inequality (equal weights)](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Exponential bound for a power of the mean](exponential-bound-for-a-power-of-the-mean.md)

## Sources

- Artur Jeż, [Recompression: A Simple and Powerful Technique for Word Equations](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), Article 4 (2016). [arXiv:1203.3705v3, §8, proof of Lemma 36, pp. 34–35](https://arxiv.org/pdf/1203.3705v3#page=34): the identity-matrix observation after Claim 5 and the determinant estimate ending in $M\le e^{c/e}$.
