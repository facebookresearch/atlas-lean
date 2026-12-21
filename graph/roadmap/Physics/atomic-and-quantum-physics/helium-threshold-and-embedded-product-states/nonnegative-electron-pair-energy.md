# Nonnegative energy of the electron pair interaction

For $\eta\ge0$ let $V_\eta$ be multiplication by $\eta/|x_1-x_2|$ on its maximal domain in $L^2(\mathbb R^6;\mathbb C)$, with $x_1,x_2\in\mathbb R^3$. Every $\Psi\in H^2(\mathbb R^6;\mathbb C)$ belongs to this domain and satisfies

$$
\langle\Psi,V_\eta\Psi\rangle=\eta\int_{\mathbb R^6}\frac{|\Psi(x_1,x_2)|^2}{|x_1-x_2|}\,dx_1\,dx_2\ge0.
$$

The maximal domain consists of the square-integrable functions whose product with the multiplier is square integrable. The integral is finite even when $\eta=0$. Values on the diagonal $x_1=x_2$ do not affect the Lebesgue integral.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^k(\mathbb R^d;\mathbb C)$ means order $k$, exponent two, applied to the real and imaginary parts.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Orthogonal coordinate split for two Coulomb particles](../free-center-of-mass-and-coulomb-spectrum/orthogonal-coordinate-split-for-two-coulomb-particles.md): for the relative coordinate $y_2=(x_2-x_1)/\sqrt{2}$.
- [Inverse-square Hardy bound in three dimensions](hardy-bound-in-three-dimensions.md): on the $y_2$ slices with unit coupling, independently of $\eta$.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for squared slice norms with bounded truncations of the multiplier.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): for removal of the truncations.
- [The zero-boundary Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/zero-boundary-sobolev-space-on-all-of-euclidean-space.md): with $p=2$ in dimension six, applied to the real and imaginary parts.
- [Hölder’s inequality for nonnegative functions](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): Cauchy–Schwarz with $p=q=2$ for $|\Psi|$ and $|\Psi|/|x_1-x_2|$.
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the pair expectation.
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=288), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §11.1, (11.4) and the relative bound following it, p. 276, Theorem 11.1, p. 277, and §11.2, the positivity argument before (11.21), p. 281.
