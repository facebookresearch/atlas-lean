# One-electron Coulomb energy form

Fix $\gamma>0$. In the kinetic normalization $-\Delta$, the attractive Coulomb energy form for a nucleus at the origin is

$$
q_\gamma[u]=\int_{\mathbb R^3}|\nabla u(x)|^2\,dx-\gamma\int_{\mathbb R^3}\frac{|u(x)|^2}{|x|}\,dx,
\qquad u\in H^1(\mathbb R^3;\mathbb C).
$$

Use the weak gradient, Euclidean distance and Lebesgue measure. Values at the origin do not affect the integrals. No normalization of $u$ is imposed.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^k(\mathbb R^d;\mathbb C)$ means order $k$, exponent two, applied to the real and imaginary parts.
- [Weak partial derivative on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Inverse-square Hardy bound in three dimensions](hardy-bound-in-three-dimensions.md): for the $L^2$ norm of $u/|x|$.
- [Hölder’s inequality for nonnegative functions](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): Cauchy–Schwarz with $p=q=2$ for $|u|$ and $|u|/|x|$.
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the product in the Coulomb integral.

## Sources

- Douglas Lundholm, [*Methods of Modern Mathematical Physics: Uncertainty and Exclusion Principles in Quantum Mechanics*](https://arxiv.org/pdf/1805.03063v1), KTH lecture notes, arXiv:1805.03063v1 (2018), §4.5.1, (4.27) and the following energy functional, p. 55.
