# Large-exponent limit of norms under a finite-moment or finite-measure hypothesis

Let $A\subseteq\mathbb R^n$ be measurable for an outer measure $\mu$, and let $f:A\to[-\infty,\infty]$ be $\mu$-measurable. Suppose that $\int_A |f|^q\,d\mu<\infty$ for at least one real $q$ with $1\le q<\infty$. Then, for real $p$ tending to infinity,

$$
\lim_{p\to\infty}\left(\int_A |f|^p\,d\mu\right)^{1/p}
=\|f\|_{L^\infty(A,\mu)}.
$$

The right side is the essential supremum of $|f|$, and the limit is in $[0,\infty]$. Instead of the finite-moment hypothesis one may assume $\mu(A)<\infty$.

## Depends on

- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Essential supremum of a function](../ess-sup.md)
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md): integrate on the measurable sets for the given outer measure, restricted to $A$.

## Proof depends on

- [Monotonicity of the integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): for $0<t<M=\|f\|_\infty$, the positive mass $m$ of $\{|f|>t\}$ satisfies $t^q m\le\int_A|f|^q$ and $t^p m\le\int_A|f|^p$. The first bound, or finite total mass, makes $m$ finite; $m^{1/p}\to1$ gives the lower limit.
- [Monotonicity of the integral almost everywhere](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): for $0<M<\infty$ and $p>q$, integrate $|f|^p\le M^{p-q}|f|^q$ almost everywhere. Under the finite-measure alternative use $\|f\|_p\le M\mu(A)^{1/p}$. If $M=\infty$ only the lower bound is needed; if $M=0$ all norms vanish.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.5, Theorem 1.49 and Remark 1.50(1), p. 24](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=27) (finite moment and alternative finite-measure assumption); [§1.1, Definition 1.1, p. 1](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=4) (measure, set and function conventions).
- Kinnunen, [§1.5, Definition 1.40, pp. 21–22](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=24) (essential supremum norm).

## Related topics

- [The $L^p$ norm tends to the $L^\infty$ norm](../lp-norms-and-the-essential-supremum/tendsto-e-lp-norm-at-top-e-lp-norm-top-o.md)
