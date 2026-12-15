# Mayordomo's characterization of constructive dimension

The constructive (effective) Hausdorff dimension of an infinite binary sequence equals the lower asymptotic density of the prefix-free complexity of its prefixes.

**Theorem (Mayordomo, 2002).** For $X \in 2^{\mathbb{N}}$ let $\dim(X)$ be its constructive Hausdorff dimension, the infimum of rationals $s \ge 0$ such that some lower semicomputable $s$-supergale succeeds on $X$ (Lutz). With $K$ prefix-free Kolmogorov complexity,

$$
\dim(X) = \liminf_{n \to \infty} \frac{K(X \upharpoonright n)}{n}.
$$

## Expansion

An $s$-supergale is a function $d$ on strings with $d(\sigma) \ge 2^{-s}(d(\sigma 0) + d(\sigma 1))$, and it succeeds on $X$ if $\limsup_n d(X\upharpoonright n) = \infty$. If $K(X\upharpoonright n) < s'n$ infinitely often for some $s' < s$, put $m(\sigma) = \sum_{\tau \succeq \sigma} 2^{-K(\tau)}$, which satisfies $m(\sigma) \ge m(\sigma 0) + m(\sigma 1)$; then $d(\sigma) = 2^{s|\sigma|} m(\sigma)$ is a lower semicomputable $s$-supergale with $d(X\upharpoonright n) \ge 2^{(s - s')n}$ infinitely often, so it succeeds on $X$. Conversely, an $s$-supergale with large value on $X\upharpoonright n$ yields, by a Kraft–Chaitin argument, short descriptions of length about $sn$ for those prefixes.

Key unstated prerequisites needed before this node is ready for formalization:

- Lutz's constructive dimension via lower semicomputable supergales
- Levin's coding theorem and the universal semimeasure
- Hausdorff dimension and its gale characterization

## Depends on

- [Kolmogorov complexity](../k.md)
- [Hausdorff dimension function](../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [Hausdorff dimension function](../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)

## Sources

- E. Mayordomo, "A Kolmogorov complexity characterization of constructive Hausdorff dimension", *Information Processing Letters* 84 (2002), 1–3, [https://doi.org/10.1016/S0020-0190(02)00343-5](https://doi.org/10.1016/S0020-0190(02)00343-5) (main theorem).
