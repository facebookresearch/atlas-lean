# Spreading intervals with unit mass and vanishing higher norms

For each integer $i\ge1$, let $f_i$ be $1/i$ on the open interval $(i,2i)$ and zero elsewhere on the real line, equipped with Lebesgue measure. For $1\le p<\infty$ its norm is

$$
 \|f_i\|_{L^p(\mathbb R)}=i^{1/p-1}.
$$

Consequently $f_i\to0$ in $L^p(\mathbb R)$ for every $1<p<\infty$. At $p=1$ the norm is always one, and the sequence has no $L^1(\mathbb R)$ limit.

## Depends on

- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable characteristic function as a bounded function](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Lebesgue measure on the real line](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Lebesgue measure of a half-open interval](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): the interval has length $i$; including its right endpoint does not affect its Lebesgue measure. Integrating the constant height $i^{-p}$ on this interval gives $i^{1-p}$.
- [Integral of a constant on a set](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrating $i^{-p}$ on an interval of length $i$ gives $i^{1-p}$. At $p=1$, the sets where $f_i$ and $f_{2i}$ are nonzero are disjoint, so $\|f_i-f_{2i}\|_1=1+1=2$. This rules out an $L^1$ limit, not just the zero limit.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.4, Example 1.36(4), p. 19](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=22) (profile, norm computation and comparison of exponents).
