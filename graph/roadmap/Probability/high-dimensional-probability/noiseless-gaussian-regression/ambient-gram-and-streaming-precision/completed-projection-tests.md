# Completed-measure bounds for Gaussian projection tests

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows in $\mathbb R^d$, $\nu=\gamma_m\otimes\operatorname{vol}_m$, and $\eta$ for the pushforward of $\gamma_m\otimes\mu$ by $(A,s)\mapsto(A,As)$, where $(As)_i=\langle A_i,s\rangle$. In particular, $\eta$ is a finite measure, not necessarily a probability. Define

$$
J_j=1+3^j2^\beta\frac{m}{\beta-j-m},\qquad
B=(2\pi)^{-m(p-1)/(2p)}H R^{\beta-m(1-1/p)}\left(\prod_{j=0}^{p-2}J_j\right)^{1/p}.
$$

The projected support is $E_{z,R}=\{(A,y):\exists v\in\mathbb R^d,\ \|v\|\le R,\ y=Az+Av\}$.

For every Borel $U$ of finite $\nu$-mass, $\eta(U)\le B\nu(U)^{1-1/p}$, and $\eta\ll\nu$. Call a set $\nu$-null-measurable if it agrees with a Borel set up to a $\nu$-null symmetric difference. On this completed sigma-algebra there is a measure $\eta_c$ agreeing with $\eta$ on every such set (where $\eta(U)$ uses the original measure's outer measure on arbitrary sets). It satisfies

$$
\eta_c(U)\le B\bigl[\nu^{\rm completion}(U)\bigr]^{1-1/p}
$$

for every such $U$ of finite completed-reference mass. For every completed-measurable $f$ with values in $[0,1]$,

$$
\int f\,d\eta_c\le B\left(\int_{E_{z,R}} f\,d\nu^{\rm completion}\right)^{1-1/p},
$$

as an extended nonnegative inequality, allowing an infinite integral on the right.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Exact Gaussian projection density under ambient ball growth](exact-density.md)
- [Hölder’s inequality for nonnegative integrals](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Expansion

State the restriction of the completed reference measure back to the original sigma-algebra, the lower-integral and $L^p$-norm identities under completion, and the agreement of densities against the original and completed measures on reference-null-measurable sets. The source prerequisites include `trim_completion`, `lintegral_completion`, `eLpNorm_completion` and `withDensity_completion_apply`.

## Sources

- [Completion on null-measurable sets and the density-test inequality](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/MeasurableTests.lean#L21-L107)
- [Selected statement and proof `measurable_test`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/MeasurableTests.lean#L109-L175)
- [Proposition A.1, pp. 26–27, (59)–(60)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=26) (accompanying preprint, 27 September 2026).
