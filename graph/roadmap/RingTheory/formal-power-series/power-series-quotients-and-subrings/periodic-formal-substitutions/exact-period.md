# A coefficient test for exact period under formal substitution

Let $K$ be a field, let $m\ge 2$ be an integer whose image in $K$ is nonzero, and let $\omega\in K^\times$ have multiplicative order $m$. In $n\ge1$ variables write $X=(x_1,\ldots,x_n)$ for the identity substitution. Consider an $n$-tuple of formal power series over $K$ of the form

$$\Phi(X)=\omega X+\sum_{j\ge2}\Phi_j(X),$$

where each $\Phi_j$ consists of the terms of total degree $j$ in each coordinate. Put $\Phi_1(X)=\omega X$ and $\Phi_{\le d}=\sum_{j=1}^d\Phi_j$. For any tuple $H$, write $[H]_r$ for its homogeneous part of total degree $r$ and $H^{\circ m}$ for its $m$-fold composition by substitution.

The compositional order of $\Phi$ is **exactly** $m$ if and only if, for every integer $k\ge1$,

$$\Phi_{mk+1}=-\frac{\omega}{m}\left[\bigl(\Phi_{\le mk}\bigr)^{\circ m}\right]_{mk+1}.$$

On the right one first discards the terms of degree greater than $mk$, then composes the resulting polynomial tuple $m$ times, and only then extracts degree $mk+1$. Exact order means that $m$ is the least positive $r$ for which $\Phi^{\circ r}(X)=X$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md), so the nonzero scalar $m\cdot1_K$ is invertible.
- [Primitive root of unity data](../../../../LinearAlgebra/special-matrices/principal-minors-of-the-fourier-matrix/root-data.md), for the scalar $\omega$ of order $m$.
- [Formal linear form in multivariate power series](../../partial-derivatives-of-multivariate-power-series/linear-form.md), for the degree-one part in each coordinate.
- [The coefficient of a multivariate formal substitution](../../lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md), for composing tuples of power series with zero constant term.
- [Admissible families of formal power series](../../lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/admissible-families.md), since a zero constant term makes each tuple substitutable.
- [Composition of regular functions](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/comp.md), for iterating the polynomial tuple obtained after truncation.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), applied to invertible tuples under composition.

## Proof depends on

- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md). If an iterate is the identity, its linear part is also the identity, so its exponent is a multiple of the order of $\omega$.
- Zhang’s equation (8) tracks how a new homogeneous term changes an iterate. For the scalar linear part, the geometric sum in equations (13)–(14) isolates the terms of degree $mk+1$. Lemma 23 shows that imposing the displayed relation also makes the intervening degrees of the $m$-fold iterate vanish.

## Expansion

Formalize the total-degree components of a composed tuple in Zhang’s equation (8), then use Lemma 23 to extend the identity of truncated iterates from degree $mk$ through degree $m(k+1)$.

## Sources

- Xue Zhang, [*Periodic multivariate formal power series*](https://doi.org/10.1016/j.laa.2022.10.017), *Linear Algebra and its Applications* **657** (2023), 32–49. Locators refer to [arXiv:2206.05525v2](https://arxiv.org/pdf/2206.05525v2): Theorem 3, p. 2; §2, p. 3, for homogeneous components and composition; §5.1, equation (8), p. 10, equations (13)–(14), p. 12, and Lemma 23 and Theorem 24, p. 13.
