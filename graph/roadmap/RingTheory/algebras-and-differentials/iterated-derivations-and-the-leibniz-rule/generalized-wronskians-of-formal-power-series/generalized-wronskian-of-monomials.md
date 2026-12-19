# Falling-factorial formula for a generalized Wronskian of monomials

**Lemma (Bostan and Dumas, proof of Theorem 3, p. 5, equation (4)).** Let $K$ be a field of characteristic zero, let $m,n\geq 1$, and let $g_j=c_jx^{\beta^{(j)}}$ for $1\leq j\leq n$, where $c_j\in K$ is nonzero, the exponents $\beta^{(j)}\in\mathbb N^m$ are pairwise distinct, and $x^\beta=\prod_{i=1}^m x_i^{\beta_i}$. Fix row multi-indices $\alpha^{(s)}\in\mathbb N^m$ with $\sum_{i=1}^m\alpha_i^{(s)}\leq s$ for $0\leq s<n$, and let $W$ be the generalized Wronskian of the $g_j$ for these rows. In $K$, write $(a)_k=a(a-1)\cdots(a-k+1)$ for the falling factorial of a nonnegative integer $a$, with $(a)_0=1$. Define the matrix $B$ over $K$ by

$$ B_{sj}=\prod_{i=1}^m (\beta_i^{(j)})_{\alpha_i^{(s)}}. $$

If $\det B=0$, then $W=0$. Otherwise $\gamma=\sum_{j=1}^n\beta^{(j)}-\sum_{s=0}^{n-1}\alpha^{(s)}$ has nonnegative coordinates, and

$$ W=\left(\prod_{j=1}^n c_j\right)\det(B)\,x^\gamma. $$

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md), for the determinant with the chosen rows.

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), to collect the signed permutation terms.

## Proof

In row $s$ and column $j$, differentiation gives zero if some $\alpha_i^{(s)}$ exceeds $\beta_i^{(j)}$; the corresponding falling-factorial entry is also zero. Otherwise the entry is $c_j B_{sj}x^{\beta^{(j)}-\alpha^{(s)}}$. A nonzero permutation term uses each row and column once, so its exponent is $\gamma$. The signed coefficients of these terms sum to $(\prod_{j=1}^n c_j)\det B$. If every permutation term is zero, both determinants vanish; if any term survives, its exponent has nonnegative coordinates and the coefficient sum determines whether the Wronskian vanishes.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), p. 5, proof of Theorem 3, the monomial factorization in and around equation (4); p. 2, proof of Lemma 1, for the ordinary derivative and falling-factorial convention.
