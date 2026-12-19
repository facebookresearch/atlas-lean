# One-electron bound with the other coordinate retained

Fix $\gamma>0$ and $j\in\{1,2\}$. Write $X=(x_1,x_2)\in\mathbb R^3\times\mathbb R^3$ and $dX=dx_1\,dx_2$ for Lebesgue measure. For every $\Psi\in H^1(\mathbb R^6;\mathbb C)$,

$$
\int_{\mathbb R^6}|\nabla_{x_j}\Psi|^2\,dX-
\gamma\int_{\mathbb R^6}\frac{|\Psi|^2}{|x_j|}\,dX
\ge-\frac{\gamma^2}{4}\|\Psi\|_2^2.
$$

The gradient is taken weakly in the three coordinates of electron $j$ only. Both integrals are finite. There is no product or exchange symmetry assumption on the state.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^k(\mathbb R^d;\mathbb C)$ means order $k$, exponent two, applied to the real and imaginary parts.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [One-electron lower bound on the form domain](hydrogenic-form-lower-bound.md)
- [The zero-boundary Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/zero-boundary-sobolev-space-on-all-of-euclidean-space.md): with $p=2$, applied to the real and imaginary parts.
- [Inverse-square Hardy bound in three dimensions](hardy-bound-in-three-dimensions.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Douglas Lundholm, [*Methods of Modern Mathematical Physics: Uncertainty and Exclusion Principles in Quantum Mechanics*](https://arxiv.org/pdf/1805.03063v1), KTH lecture notes, arXiv:1805.03063v1 (2018), §7.1, (7.4) and the first displayed comparison in the proof of Theorem 7.1, pp. 94–95, for one nucleus at the origin, two electrons and mass $1/2$; §4.5.1, first display on p. 57.
