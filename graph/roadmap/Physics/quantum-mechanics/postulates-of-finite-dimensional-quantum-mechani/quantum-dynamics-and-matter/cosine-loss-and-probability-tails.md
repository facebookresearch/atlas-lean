# A tail criterion for sublinear loss of the cosine transform

Let $\nu$ be a Borel probability measure on $\mathbb R$. For real $t$ set

$$
L(t)=1-\operatorname{Re}\int_{\mathbb R}e^{itx}\,d\nu(x)
=\int_{\mathbb R}(1-\cos(tx))\,d\nu(x).
$$

For $R>0$ let $F(R)=\nu(\{x\in\mathbb R:|x|>R\})$. Then

$$
\lim_{\substack{t\to0\\t\ne0}}\frac{L(t)}{|t|}=0
\quad\Longleftrightarrow\quad
\lim_{R\to\infty} R F(R)=0.
$$

Only the real part of the characteristic function enters the test.
Neither symmetry of $\nu$ nor finiteness of its first absolute moment
is assumed.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Interchanging iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

Separate the estimate using the truncated second moment from the
converse estimate using a time average. Check both estimates for
measures with atoms at the truncation points.

## Sources

This criterion is derived here for the distribution of energy differences
in the short-time survival test. It is stated for arbitrary real probability
laws.
