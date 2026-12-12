# The Gaussian kernel is a radial mixture of uniform ball densities

Let $m\ge1$ be an integer and $\delta>0$. Let $g_\delta$ be the density of $N(0,\delta^2 I_m)$ on Euclidean $\mathbb R^m$, $e_1$ the first unit coordinate vector, and $v_m$ the Lebesgue volume of the open unit ball. For every $r\in\mathbb R$ put

$$
w_\delta(r)=v_m r^m\frac r{\delta^2}\,g_\delta(re_1).
$$

The function $w_\delta$ is measurable on $\mathbb R$. It is nonnegative on $(0,\infty)$ and its integral over $(0,\infty)$ is one. For every $y\in\mathbb R^m$,

$$
g_\delta(y)=\int_{\|y\|}^\infty\frac{w_\delta(r)}{v_m r^m}\,dr,
$$

where the integration is on $r>\|y\|$. The mixed densities are uniform on open balls of radius $r$.

## Depends on

- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

State the radial derivative and the zero limit at infinity, the improper tail-integral identity for that derivative, and the volume scaling of the open ball used in the mass-one identity. The source prerequisites include `gaussianRadial_deriv`, `gaussianRadial_tendsto`, `gaussianRadial_tail` and `volume_ball_eq`.

## Sources

- [Radial-mixture clause `RadialMixtureRepresentation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/MemoryPrecision/PointwiseMain.lean#L18-L24), with [its proof within `pointwise_density`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/MemoryPrecision/PointwiseMain.lean#L94-L104).
- [Label dimension, unit-ball volume, Gaussian kernel and weight](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/RadialMixture.lean#L18-L47)
- [Radial derivative and ball-mixture formula](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/RadialMixture.lean#L108-L188)
- [Nonnegativity, measurability, normalization and tail integral](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/RadialMixture.lean#L190-L252)
- [Proposition A.5, p. 29, (64) and the normalization argument](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=29) (accompanying preprint, 27 September 2026).
