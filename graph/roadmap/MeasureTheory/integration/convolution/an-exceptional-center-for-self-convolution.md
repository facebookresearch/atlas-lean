# An exceptional center for self-convolution

Let $n\ge1$ and let $f:\mathbb R^n\to\mathbb R$ be Lebesgue measurable and even, $f(-y)=f(y)$. Suppose $f\in L^1(\mathbb R^n)$ but $f\notin L^2(\mathbb R^n)$. For Lebesgue-almost every center $x$, the self-convolution integral is absolutely convergent:

$$
\int_{\mathbb R^n}|f(y)f(x-y)|\,dy<\infty.
$$

At $x=0$, however, $f(y)f(-y)=|f(y)|^2$ is nonnegative and

$$
\int_{\mathbb R^n}f(y)f(-y)\,dy
=\int_{\mathbb R^n}|f(y)|^2\,dy=+\infty
$$

as an **extended nonnegative Lebesgue integral**. Thus no finite convolution integral exists at the origin. This concerns the integral at a prescribed center, not a prescribed value at zero of an $L^1$ representative of the output.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): for this measurable real input, $f\in L^1$ gives a finite first absolute integral, whereas $f\notin L^2$ means $\int |f|^2=+\infty$.
- [Measurable function](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): on the source use the Lebesgue σ-algebra and on the real target use its Borel σ-algebra.
- [Lower Lebesgue integral](../nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Measurable sets are $G_\delta$ sets up to null sets](../../lebesgue-measure/lebesgue-measurability/null-measurable-set-iff-exists-is-g.md): take a Borel superset of each Lebesgue-measurable sublevel set with null difference. The lifted null error is null in the product, by localization and integration of the translated sections as in Remarks 3.3(1)–(3).
- [Lebesgue measure under an invertible affine map](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): for each fixed $y$, translation $x\mapsto x-y$ preserves volume. Thus $\int |f(x-y)|\,dx=\|f\|_1$; the same fact for indicator functions controls translated sections of the open null-set covers.
- [Integrability of the convolution integrand](integrability-of-the-convolution-integrand/integrable-comp-sub-mul-of-integrable-fi.md): the map $(x,y)\mapsto f(y)f(x-y)$ is integrable on the product for integrable input, also when $f$ is only Lebesgue measurable.
- [Tonelli's theorem for iterated integrals](../product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): apply Tonelli to the magnitude. For fixed $y$, translation invariance gives $\int |f(x-y)|\,dx=\|f\|_1$, so the double integral is $\|f\|_1^2$. The inner integral in $y$ is therefore finite for almost every $x$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.1, Remark 3.5, p. 61](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64); [Theorem 3.4, integrable-input case, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63) and [Remarks 3.3(1)–(3), completed Lebesgue measurability, pp. 58–59](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=61).
