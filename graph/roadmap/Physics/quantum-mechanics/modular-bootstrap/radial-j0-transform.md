# Planar radial Fourier transform in the shifted-dimension variable

Use the planar Fourier convention $\widehat f(y)=\int_{\mathbb R^2} f(r)e^{-2\pi i r\cdot y}\,d^2r$. For $f(r)=g(|r|^2/2)$ put $t=|r|^2/2$ and $s=|y|^2/2$. If $\int_0^\infty|g(t)|\,dt<\infty$, the radial formula for real $s\ge0$ is

$$
\widehat g(s)=2\pi\int_0^\infty g(t)J_0(4\pi\sqrt{st})\,dt,
\qquad J_0(z)=\sum_{k=0}^\infty\frac{(-1)^k(z^2/4)^k}{(k!)^2}.
$$

In particular, $e^{-2\pi\beta t}$ transforms to $\beta^{-1}e^{-2\pi s/\beta}$ for $\beta>0$. The combination $e^{-2\pi\beta t}-\beta^{-1}e^{-2\pi t/\beta}$ is odd for this transform. The radial Fourier plane has dimension two for every $c$ in the Virasoro problem.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Positive-definite real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [The character-weighted Fourier integral](../../../Analysis/harmonic-analysis/fourier-transform/fourier-integral-for-a-bilinear-pairing/the-character-weighted-fourier-integral.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Modulus of a complex number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Bessel function of the first kind](../../../Analysis/special-functions/bessel-functions/bessel-j.md)
- [The recursive factorial function](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)

## Proof depends on

- [Angular average for the Bessel function of order zero](../../../Analysis/special-functions/bessel-functions/angular-average-for-the-bessel-function-of-order-zero.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable representative for a countably generated target](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/measurable-function-version.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [The radial factor in the plane integral](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Cosine of a complex difference](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-difference.md)
- [Equality of unit-circle exponentials](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Expansion

- Absolute integrability and the normalization in the squared-radius variable.
- The Fourier-odd combination of the two Gaussian profiles.
- Conditions for continuation in the shifted-dimension variable.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), §2.3, (2.8)–(2.10), p. 10 (not read; unverified).
