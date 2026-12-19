# Local selection bound for weighted Gaussian projections

Let $d,m,p,N$ be natural numbers with $1\le m\le d$ and $p\ge2$. Let $H>0$, $K\ge1$ and $\beta>m+p-2$, and assume $J_j=1+3^j2^\beta m/(\beta-j-m)\le K^d$ for $0\le j\le p-2$. For each $w<N$ let $\mu_w$ be a finite Borel measure on $\mathbb R^d$ with $\mu_w(\overline B(x,r))\le H r^\beta$ for all centres and $r>0$. Let the measurable nonnegative tests $g_w(A,y)$ sum to at most one at every row–label pair. Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows in $\mathbb R^d$ and $\eta_\lambda$ for the pushforward of $\gamma_m\otimes\lambda$ by $(A,s)\mapsto(A,As)$.

For every $z\in\mathbb R^d$ and $r>0$, one has

$$
\sum_{w<N}\int g_w\,d\eta_{\mu_w|_{\overline B(z,r)}}
\le (192K)^d N^{1/p}H r^\beta.
$$

The measures are restricted to a common closed ball, not normalized separately to probability measures. The expression is a nonnegative integral for each test, and the empty family $N=0$ is allowed, with an empty sum equal to zero.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Exact Gaussian projection density under ambient ball growth](exact-density.md)
- [A common finite-volume support for Gaussian projections of the unit ball](common-projected-unit-ball-support.md)
- [Hölder’s inequality for nonnegative integrals](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Expansion

State the test inequality for a density supported almost everywhere on an arbitrary measurable set, the common-support test bound for the normalized laws on the unit ball, and the affine reconstruction and label scaling for the restriction to the original closed ball. The source uses `density_test_bound`, `normalized_weighted_selection`, `realNormalize_reconstruct` and `projectionLaw_affine`.

## Sources

- [Translation, dilation and reweighting of the restricted measures](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/WeightedSelection.lean#L19-L88)
- [Weighted selection on a common unit support](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/WeightedSelection.lean#L135-L200)
- [Unnormalized local bound `localized_weighted_selection`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/WeightedSelection.lean#L202-L233)
- [Lemma 7.1, pp. 20–21, for selection on a common data domain](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=20) (accompanying preprint, 27 September 2026).
