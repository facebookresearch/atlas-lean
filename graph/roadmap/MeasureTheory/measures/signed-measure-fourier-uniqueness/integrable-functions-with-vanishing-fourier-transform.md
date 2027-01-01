# Integrable functions with vanishing Fourier transform vanish almost everywhere

Let $n\ge1$ and let $f\colon\mathbb R^n\to\mathbb C$ be integrable for Lebesgue measure. If

$$
\int_{\mathbb R^n}f(x)\,e^{-ix\cdot\xi}\,dx=0\qquad\text{for every }\xi\in\mathbb R^n,
$$

then $f=0$ almost everywhere. Consequently two integrable functions with the same Fourier transform agree almost everywhere.

## Depends on

- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Differences of finite measures are determined by their Fourier transforms](to-signed-measure-sub-eq-of-char-fun-sub.md): applied to the finite measures with densities $(\operatorname{Re}f)^\pm$ and $(\operatorname{Im}f)^\pm$ against Lebesgue measure.
- [Radon–Nikodym derivative of a measure with a density](../../absolute-continuity-densities/measures-with-a-density/rn-deriv-with-density.md): equal finite measures with densities against the $\sigma$-finite Lebesgue measure have densities equal almost everywhere.
- [Integrating against a measure with a density](../../absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): computes the characteristic functions of these measures from the positive and negative parts of the real and imaginary parts of the phase.
- [Passing a continuous linear map through a Bochner integral](../../integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): complex conjugation passes through the integral, so the transform of $\overline f$ at $\xi$ is the conjugate of that of $f$ at $-\xi$, and the real and imaginary parts of $f$ also have vanishing transforms.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
