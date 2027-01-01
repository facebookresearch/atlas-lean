# Integrability of a quenched log partition function

Let $(\Omega,P)$ and $(S,\lambda)$ be probability spaces. Let $H:\Omega\times S\to\mathbb R$
be jointly measurable, and write $\mathbb E$ for expectation under $P$. Suppose

$$
\int_S \mathbb E\bigl[|H(\cdot,s)|+e^{H(\cdot,s)}\bigr] \,d\lambda(s)<\infty.
$$

For each $\omega\in\Omega$ let $Z(\omega)=\int_S e^{H(\omega,s)}\,d\lambda(s)$, initially
as a nonnegative integral that may be infinite. Then $0<Z<\infty$ almost surely and the
quenched log partition function $Y=\log Z$ is integrable under $P$, taking $Y=0$ on the
exceptional set. For $y^+=\max(y,0)$ and $y^-=\max(-y,0)$ the bounds are

$$
Y^+\le Z,\qquad Y^-\le\int_S |H(\omega,s)|\,d\lambda(s)
\quad\text{almost surely}.
$$

In particular, the mean lies between the following finite quantities:

$$
\int_S \mathbb E[H(\cdot,s)]\,d\lambda(s)
\le \mathbb E Y \le \log\mathbb E Z.
$$

The inner expectation on the left may be set to zero on the $\lambda$-null set of nonintegrable sections.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md), with constant kernel $\lambda$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Strict convexity of the exponential](../../../Analysis/convex-analysis-and-variations/convex-functions/convexity-of-powers-exponentials-and-logarithms/strict-convexity-of-the-exponential.md)
- [Strict Jensen inequality for averages](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/strict-jensen-for-integrals.md), including the almost everywhere constant case.
- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

The intermediate bounds are $\int_S H(\omega,s)\,d\lambda(s)\le Y(\omega)$ on the set of
integrable sections and $e^{\mathbb E Y}\le\mathbb E Z$ once $Y$ is integrable.

## Sources

- The criterion in this form is derived here. For the integral conventions and the convexity inequality,
  see Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `MeasureTheory.Integrable`
  and `StrictConvexOn.ae_eq_const_or_map_average_lt`.
