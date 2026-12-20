# The Reynolds projection of a Laplacian algebra

Let $V$ be a finite-dimensional real Euclidean space and write $S=\mathbb R[V]=\mathbb R[x_1,\ldots,x_n]$ in orthonormal coordinates. Let $A\subseteq S$ be a unital real subalgebra that contains $r^2=\sum_i x_i^2$ and satisfies $\Delta A\subseteq A$, where $\Delta=\sum_i \partial_i^2$ and $\partial_i=\partial/\partial x_i$.

Write $S_d$ for the homogeneous polynomials of degree $d$ and $A_d=A\cap S_d$. For $f=\sum_\alpha c_\alpha x^\alpha$, let $f(\partial)=\sum_\alpha c_\alpha\partial_1^{\alpha_1}\cdots\partial_n^{\alpha_n}$. On $S_d$ use the real inner product

$$
\langle f,g\rangle_d=f(\partial)g\qquad(f,g\in S_d).
$$

The right side is constant. In the monomial basis of $S_d$ the inner product is diagonal, with weight $\alpha!=\prod_i\alpha_i!$ on $x^\alpha$.

Let $\Pi_d:S_d\to A_d$ be orthogonal projection for this inner product. Since $A$ is graded, $\Pi=\bigoplus_{d\ge0}\Pi_d:S\to A$ fixes $A$ pointwise. Mendes–Radeschi's projection is an **$A$-linear retraction**: for $f\in A$ and $g\in S$,

$$
\Pi(fg)=f\,\Pi(g).
$$

This identity only requires one factor to belong to $A$; it does not assert that $\Pi$ preserves products of arbitrary polynomials.

## Depends on

- [Laplacian algebra of polynomials](../is-laplacian-algebra.md) specifies the squared-radius and Laplacian-closure hypotheses (Definition 4, p. 5).
- Mendes–Radeschi, §5.1, p. 14, specify the constant-coefficient differential operator and the inner product used in each degree.

## Proof depends on

- Lemma 21 (p. 15) expresses the higher derivative contractions recursively using ordinary multiplication and the Laplacian.
- Corollary 22 (p. 15) gives the grading of $A$ and shows that $f(\partial)$ takes $A$ to $A$ whenever $f\in A$.
- Adjointness (2) (p. 14) identifies the adjoint of multiplication by a homogeneous $f$ with $f(\partial)$, so for $f\in A_k$ and $d\ge k$ that multiplication carries $A_{d-k}^{\perp}\subseteq S_{d-k}$ into $A_d^{\perp}\subseteq S_d$.

## Expansion

Formalize the projections for the specified homogeneous inner products and the $A$-linearity of their direct sum.

## Sources

- Ricardo A. E. Mendes and Marco Radeschi, [*Laplacian algebras, manifold submetries and the inverse invariant theory problem*](https://doi.org/10.1007/s00039-020-00532-6), *Geom. Funct. Anal.* **30** (2020), no. 2, 536–573. Locators refer to [arXiv:1908.05796v2](https://arxiv.org/pdf/1908.05796v2): Definition 4, p. 5; §5.1, (2), p. 14; §5.2, Lemma 21, Corollary 22 and the degreewise projection, p. 15; the algebraic assertion of Theorem 23, p. 16.
