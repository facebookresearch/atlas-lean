# Two-scale inverse-distance integral on the sphere

Let $d,m,r,q$ be natural numbers, $m,r,q\ge1$, $k=m+r<d-1$, and $r\ge q$. Take a measure $\rho$ on the unit sphere of $\mathbb R^d$ and $B,D>0$. For every ambient center $z$ and every $t>0$, suppose the closed ball of radius $t$ about $z$ has $\rho$-mass at most $Bt^k$ and at most $Dt^{d-1}$. Let $s$ be a sphere point and $V$ a real linear subspace of $\mathbb R^d$ of dimension at most $q-1$. Then

$$
\int \left(\|u-s\|^{-r}\,\operatorname{dist}(u-s,V)^{-m}\right)\,d\rho(u)
\ \le\ e^{9d} B\bigl(1+\max(0,\log(D/B))\bigr).
$$

The two reciprocals are computed in the reals, with inverse of zero set to zero, then raised to the indicated powers. Their product is embedded in the extended nonnegative reals for the integral. The subspace $\{0\}$ is allowed.

## Depends on

- [Unit sphere](../../unit-sphere.md)
- [Nonnegative Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Unit sphere](../../unit-sphere.md)
- [Nonnegative Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Expansion

Separate the radial tube covering and the dyadic shell summation before formalizing the estimate. `AmbientGrowth.radial_tube` and `AmbientGrowth.shell_mixed_inverse` locate these prerequisites.

## Sources

- [`OAI.CurrentProjection.localGrowth_mixed_inverse`, `MixedGeometry.lean`, lines 462–475](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/MixedGeometry.lean#L462-L475), with `mixedInverse` at lines 174–175.
- OpenAI, [*Replacing Gaussian observations in memory-constrained inference*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf), Theorem 3.1, pp. 10–11, Eqs. (12)–(13), for the shell estimate with an absolute constant.
