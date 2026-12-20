# Fixed-horizon Euclidean success in the remaining dimension

At the specified quadratic width and sample budget, the probability of a small Euclidean output error is bounded by a real power of the tolerance.

There exist a real $C\ge2$ and a natural $d_0$ such that the following holds for natural $d,j,m$ with $d\ge d_0$ and $d/2+2j\le m\le d$, where $d/2+2j\le m$ is a real inequality. Let $\eta>0$ be any real tolerance. Use a [fixed-horizon Gaussian stream](../models/subsphere-tests-and-fixed-horizon-streams.md) in $\mathbb R^m$ with exactly $2^{d^2}$ states and length $T=j\lfloor d/32\rfloor$. An independent seed $\omega$ with any probability law $\rho$ on a measurable space selects its initial PMF, transition PMFs, and output probability measure on $\mathbb R^m$ for each terminal state. At step $t$ the observation is an independent standard Gaussian row $x_t$ and its exact label $\langle x_t,s\rangle$, where $s$ is uniform on the unit sphere of $\mathbb R^m$. There is no stopping and no restriction to unit outputs.

For almost every seed, require all transition atom maps to be Borel measurable in the observation. Let $q_\eta(s,\omega,x)$ be the mass of the event $\|y-s\|\le\eta$ for the terminal output law formed by composing the PMFs and the state-dependent output measure. Require this conditional mass to be almost-everywhere measurable under the sphere law times the seed–row product law. Its nonnegative lower integral $P(\eta)$ against that law satisfies

$$
P(\eta)\le (C^{j+1}\eta)^{d/32}.
$$

The exponent $d/32$ is real, though the quotient in $T$ is natural. This is a Euclidean-distance bound with ambient outputs, not the affine-suffix angular bound. The statement includes $j=0$ and does not cap $\eta$ from above.

## Expansion

State the ambient-output cap bound and the one-seed finite-state continuation estimate with its dimension-dependent block size. Separate the real-power calculation from the a.e.-measurable product integration; the affine angular theorem has different premises and a different loss.

## Depends on

- [Affine subsphere tests and fixed-horizon Gaussian streams](../models/subsphere-tests-and-fixed-horizon-streams.md)
- [Characterization of Borel rules](../borel-rules-iff.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Unit Sphere](../unit-sphere.md)
- [Sphere law](../sphere-law.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)

## Proof depends on

- [Terminal output mass](../output-law-apply.md)

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Fixed.dimension_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Estimates/FixedPrecision.lean#L155-L182).
- [Stream model and exact proposition `DimensionEstimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L229-L291).
