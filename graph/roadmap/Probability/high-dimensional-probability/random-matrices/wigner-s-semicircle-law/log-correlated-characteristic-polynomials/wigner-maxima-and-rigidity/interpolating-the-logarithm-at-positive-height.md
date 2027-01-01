# Interpolating the logarithm at positive height

For $h>0$, put $g_h(t)=\tfrac12\log(t^2+h^2)$. Fix $0<d\le h/2$ and $0\le\theta\le1$. For real $t\ne0$ let

$$
D(t)=(1-\theta)g_h(t-\theta d)+\theta g_h(t+(1-\theta)d)-\log|t|.
$$

Then $D(t)\ge0$ and, with any finite value assigned at zero,

$$
\int_{\mathbb R} D(t)\,dt\le \frac{9\pi h}{8}.
$$

The weights give mean displacement zero. The pointwise bound compares logarithms, not their exponentials.

## Depends on

- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Arctangent integral](../../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-over-rectangles/integral-div-add-sq.md)

## Sources

Derived here for the comparison between a real interval and a grid above it.
