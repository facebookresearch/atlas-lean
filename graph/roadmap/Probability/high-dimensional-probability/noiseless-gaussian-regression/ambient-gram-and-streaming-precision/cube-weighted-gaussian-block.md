# One Gaussian block propagates local mass on the paired-coordinate cube

Let $d\ge16$, $n=\lfloor d/2\rfloor$, $p=\lfloor n/4\rfloor$, $1\le k\le p$, $N\ge1$ and $L\ge0$. A cube signal $u\in[-1/2,1/2]^n$ with uniform measure $du$ is embedded in the unit sphere by

$$
s(u)=n^{-1/2}(u_1,\ldots,u_n,\sqrt{1-u_1^2},\ldots,\sqrt{1-u_n^2},0,\ldots,0).
$$

For each $w<N$, take measurable $0\le h_w\le1$ on the cube with

$$
\int_{\|u-z\|\le\sqrt n\,r} h_w(u)\,du\le Lr^{3n/4}
\qquad(z\in\mathbb R^n,\ r>0).
$$

For measurable $g_w\ge0$ on the row–label space summing to at most one pointwise, let $h(u)=\mathbb E_A\sum_w h_w(u)g_w(A,As(u))$ for $k$ independent standard Gaussian rows in $\mathbb R^d$. Then $h$ satisfies the same cube-ball bound with coefficient $C^n N^{1/p} L$ for one universal $C\ge1$. This uses balls in the cube coordinates and includes $L=0$. The exponent $3n/4$ is real.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Completed-rule Gaussian policies and prior-dependent admissibility](../models/completed-early-stopping-policy.md), for the cube chart and prior only.
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Local selection bound for weighted Gaussian projections](localized-gaussian-weighted-selection.md)

## Expansion

State the weighted-image mass identity for the cube embedding, the ambient closed-ball growth estimate for a weighted cube image, and the inclusion of the image of a nonempty local cube ball in an ambient ball of radius $4r$. Record the coefficient estimate at the cube exponent $3n/4$ and the zero-coefficient case of the mass bound. The source prerequisites include `weightedBlock_mass_identity`, `cube_weighted_ambient`, `cubeBall_embedding_subset` and `cube_J_bound`.

## Sources

- [Cube chart, scaled balls and local mass condition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeGeometry.lean#L18-L67)
- [Coefficient bound and chart-to-ambient transfer](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeBlock.lean#L21-L75)
- [Cube block statement, including the zero-coefficient case](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/CubeBlock.lean#L111-L159)
- [Corollary 8.2, pp. 23–24; the measurable routing tests are specified in the Lean source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=23) (accompanying preprint, 27 September 2026).
