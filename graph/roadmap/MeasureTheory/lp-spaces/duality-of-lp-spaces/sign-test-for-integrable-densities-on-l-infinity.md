# The sign test for integrable densities on $L^\infty$

Let $\mu$ be a positive Radon measure on $\mathbb R^n$, and take real $L^1(\mu)$ and $L^\infty(\mu)$, with functions identified up to $\mu$-almost-everywhere equality. Each $g\in L^1(\mu)$ defines a bounded linear functional on $L^\infty(\mu)$ by

$$
T_g(f)=\int_{\mathbb R^n}f g\,d\mu.
$$

Let $s$ have value $1$ on $\{g>0\}$, value $-1$ on $\{g<0\}$, and value zero elsewhere. This measurable test satisfies $\|s\|_\infty\le1$ and $T_g(s)=\|g\|_1$. If $g=0$ almost everywhere then $s$ also has norm zero.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Essential supremum of a function](../essential-supremum/ess-sup.md)
- [Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Hölder's inequality with an essentially bounded factor](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): if $f$ is essentially bounded, its product with the integrable density is integrable.
- [Norm of an integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the pointwise product $gs=|g|$ gives the integral for this test.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.1, Theorem 5.1, p. 113](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=116), [the $p=\infty$ case and its sign test, p. 114](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=117).

## Related topics

- [An integral pairing that attains the norm](../../not-yet-classified/lp-norm-pairing/exists-integral-mul-eq-lp-norm.md)
- [Isometric embedding by integration of scalar products](../../not-yet-classified/lp-norm-pairing/isometry-mul-lp-pairing.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](dual-of-l1/l1-dual-sigma-finite.md)
