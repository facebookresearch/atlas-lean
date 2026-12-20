# Weak limits of concentrating interval densities

On the real line with Lebesgue measure, consider the shrinking intervals $I_n=[0,1/n]$, $n\ge1$.

**Unit mass.** The densities $h_n=n\mathbf 1_{I_n}$ tend to zero almost everywhere and satisfy $\|h_n\|_1=1$, but they have no weak limit in $L^1(\mathbb R)$. As measures, $h_n\,dx$ converge to the unit point mass at zero on compactly supported continuous tests: for each such real $\varphi$,

$$
 \lim_{n\to\infty}\int_{\mathbb R}\varphi(x)h_n(x)\,dx=\varphi(0).
$$

**Unit $L^p$ norm.** For $1<p<\infty$, let $f_n=n^{1/p}\mathbf 1_{I_n}$. Then $f_n\rightharpoonup0$ in $L^p(\mathbb R)$, meaning that $\int f_n g\,dx\to0$ for every $g\in L^{p/(p-1)}(\mathbb R)$. The convergence is not in $L^p$ norm, since $\|f_n\|_p=1$ for each $n$. In contrast, for $1\le q<p$ one has $\int_{\mathbb R}|f_n|^q\,dx=n^{q/p-1}$, so $f_n\to0$ in $L^q(\mathbb R)$.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): on the Lebesgue line every bounded measurable test gives a continuous functional on $L^1$, including the interval indicators used below.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../duality-of-lp-spaces/dual-lp-interior.md): the $L^{p/(p-1)}$ pairings test all continuous linear functionals in the second normalization.
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Almost everywhere](../../measures/measures-and-countable-additivity/measures/ae.md)
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): a putative weak $L^1$ limit has zero integral on intervals away from the origin, so its value is zero almost everywhere there. The indicator of $[0,1]$ then gives a contradiction: each density pairs to one while the only possible $L^1$ limit pairs to zero.
- [Integral against a scalar point-mass measure](../../signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): with scalar weight one this evaluates the target at zero. For the densities, the error of the normalized interval average is bounded by $\sup_{0\le x\le1/n}|\varphi(x)-\varphi(0)|$, which tends to zero by continuity.
- [Hölder's inequality for functions with values in $[0, \infty]$](../h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the pairing in the second case is bounded by the conjugate norm of the test restricted to $I_n$. Indeed, for $p'=p/(p-1)$ the factor $n^{1/p}|I_n|^{1/p}$ is one.
- [Lebesgue measure of a half-open interval](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md) and [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): adding the null endpoint does not change the length $1/n$. Thus $\int h_n=1$ and $\int |f_n|^q=n^{q/p}/n$, including $q=p$ for the unit norm.
- [Dominated convergence theorem for nonnegative functions](../../integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): the functions $|g|^{p'}\mathbf1_{I_n}$ tend to zero off the singleton $\{0\}$ and are dominated by the integrable $|g|^{p'}$. Their integrals, and hence the restricted $L^{p'}$ norms, tend to zero.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.4, Examples 5.19(2–3), pp. 136–137](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=139), including [the weak-limit contradiction and the finite-exponent calculation, p. 137](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=140). [Definition 5.17, p. 135](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=138) specifies the dual tests; [§5.3, Definition 5.12, p. 131](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=134) specifies the continuous compactly supported measure tests.

## Related topics

- [Bounded almost everywhere convergent sequences in $L^p$, $1 < p < \infty$, converge weakly](bounded-almost-everywhere-convergent-sequences/tendsto-integral-mul-of-ae-tendsto-of-e.md)
