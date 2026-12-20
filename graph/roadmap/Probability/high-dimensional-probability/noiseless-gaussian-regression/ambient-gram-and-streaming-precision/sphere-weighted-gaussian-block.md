# One Gaussian block propagates ambient growth on the sphere

Let $d\ge16$, $p=\lfloor d/8\rfloor$, $1\le m\le p$ and $N\ge1$. For $(d-1)/2\le\alpha\le d/2$ and $H>0$, take measurable $0\le h_w\le1$ on the unit sphere for $w<N$. Write $\sigma_d$ for normalized sphere measure. Assume each $h_w$ has weighted measure $h_w\sigma_d$ satisfying $(h_w\sigma_d)(\overline B(z,r))\le H r^\alpha$ for all ambient $z$ and $r>0$. Let $g_w(A,y)$ be measurable and nonnegative with $\sum_w g_w(A,y)\le1$ pointwise. Define the new weight by the nonnegative integral $h(s)=\mathbb E_A\sum_w h_w(s)g_w(A,As)$ over $m$ independent standard Gaussian rows.

There is one universal $C\ge1$ such that $h\sigma_d$ has the same ambient closed-ball growth exponent $\alpha$ and coefficient at most $C^d N^{1/p}H$. The measures $h_w\sigma_d$ and $h\sigma_d$ are not renormalized.

## Depends on

- [Ambient closed-ball growth of a measure](ambient-ball-growth.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Sphere Law](../sphere-law.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Local selection bound for weighted Gaussian projections](localized-gaussian-weighted-selection.md)
- [Dimension-scale bounds for the inverse Gram coefficients](dimension-scale-gram-coefficients.md)

## Expansion

State the identity equating the mass of the new weight on the preimage of a Borel set with the sum of tests against the projection laws of the weighted image measures restricted to that set (`weightedBlock_mass_identity`). Include the pushforward of each sphere weight under the inclusion of the sphere into the ambient Euclidean space.

## Sources

- [Definition of the new weight](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/WeightedImage.lean#L25-L41)
- [Weighted-image mass identity](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/WeightedImage.lean#L89-L126)
- [Sphere ball condition and `coefficient_step`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CoefficientStep.lean#L20-L74)
- [Proposition B.6, pp. 34–35; the exact routing interface is in the Lean source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=34) (accompanying preprint, 27 September 2026).
