# The sign test for integrable densities on $L^\infty$

Let $\mu$ be a positive Radon measure on $\mathbb R^n$, and take real $L^1(\mu)$ and $L^\infty(\mu)$, with functions identified up to $\mu$-almost-everywhere equality. Each $g\in L^1(\mu)$ defines a bounded linear functional on $L^\infty(\mu)$ by

$$
T_g(f)=\int_{\mathbb R^n}f g\,d\mu.
$$

The supremum of $|T_g(f)|$ over $\|f\|_\infty\le1$ is attained by $f=\operatorname{sgn}(g)$, where the sign takes values $1$, $-1$, or $0$ according as $g$ is positive, negative, or zero. In particular,

$$
T_g(\operatorname{sgn}(g))=\int_{\mathbb R^n}|g|\,d\mu=\|g\|_1=\|T_g\|.
$$

Thus $g\mapsto T_g$ embeds $L^1(\mu)$ linearly and isometrically into the continuous dual of $L^\infty(\mu)$. This concerns the functionals defined by integrable densities; it does not identify them with the entire dual.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Essential supremum of a function](../essential-supremum/ess-sup.md)
- [Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Hölder's inequality with an essentially bounded factor](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): if $f$ is essentially bounded, its product with the integrable density is integrable.
- [Norm of an integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $|T_g(f)|\le\int|fg|\,d\mu\le\|f\|_\infty\|g\|_1$. For the measurable sign test, $|f|\le1$ and $fg=|g|$, so the upper bound on the unit ball is sharp, including for the zero density.
- [Additivity of the integral of integrable functions](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): integration is additive in the test function and in the density.
- [Homogeneity of the integral](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): real scalar multiplication passes through the integral in either factor.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.1, Theorem 5.1, p. 113](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=116), [the $p=\infty$ case and its sign test, p. 114](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=117).

## Related topics

- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](dual-of-l1/l1-dual-sigma-finite.md)
