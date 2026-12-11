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
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lower Lebesgue integral](../nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Measurable sets are $G_\delta$ sets up to null sets](../../lebesgue-measure/lebesgue-measurability/null-measurable-set-iff-exists-is-g.md): to use the original representatives, write a Lebesgue-measurable sublevel set as a Borel set minus a null error. Subtraction $(x,y)\mapsto x-y$ and projection $(x,y)\mapsto y$ have Borel preimages of Borel sets. For a null error covered by an open set $U$, each lifted error in $Q_k\times Q_k$, with $Q_k=[-k,k]^n$, has outer measure at most $|Q_k||U|$: for subtraction, integrate the translated sections in $x$ first. Let $|U|$ tend to zero, then take the countable union of boxes. Both factors and hence their product are measurable for completed Lebesgue measure.
- [Integrability of the convolution integrand](integrability-of-the-convolution-integrand/integrable-comp-sub-mul-of-integrable-fi.md): the map $(x,y)\mapsto f(y)f(x-y)$ is integrable on the product for integrable input, also when $f$ is only Lebesgue measurable.
- [Tonelli's theorem for iterated integrals](../iterated-integrals/lintegral-lintegral-swap.md): apply Tonelli to the magnitude. For fixed $y$, translation invariance gives $\int |f(x-y)|\,dx=\|f\|_1$, so the double integral is $\|f\|_1^2$. The inner integral in $y$ is therefore finite for almost every $x$.
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): evenness turns the origin section into the square of the input. Its integral is infinite precisely because the input is not square integrable.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§3.1, Remark 3.5, p. 61](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=64); [Theorem 3.4, integrable-input case, p. 60](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=63) and [Remarks 3.3(1)–(3), completed Lebesgue measurability, pp. 58–59](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=61).
