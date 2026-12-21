# Splitting an order interval under addition in real $L^p$

**Lemma.** Let $\mu$ be a positive [Radon measure](../../measures/regular-measures/radon-measures/regular.md) on $\mathbb R^n$, let $1\le p<\infty$, and write $E=L^p(\mathbb R^n,\mu;\mathbb R)$ for the [real $L^p$ space](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md). Interpret inequalities $\mu$-almost everywhere. If $f,h,g\in E$ satisfy $f,h\ge0$ and $0\le g\le f+h$, the pointwise minimum $g_1=\min\{g,f\}$ and the remainder $g_2=g-g_1$ belong to $E$ and satisfy

$$
 g=g_1+g_2,\qquad 0\le g_1\le f,\qquad 0\le g_2\le h.
$$

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

- [Monotonicity of the integral almost everywhere](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): domination by $f$ gives $L^p$ membership for the pointwise minimum.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, §5.1, proof of Theorem 5.2, step (11), [p. 121](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=124), pointwise-minimum construction in the proof of additivity.
