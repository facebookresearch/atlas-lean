# Angular success of a fixed-horizon suffix on an affine subsphere

With a width bound and enough dimension left in the affine test, a fixed-horizon Gaussian suffix has angular success bounded by a power of the ratio of the angular tolerance to the test radius.

There is a natural $d_0$ such that for all natural $d\ge d_0$ and $k$ with $\lfloor(d+1)/2\rfloor+2k\le d$, the following holds. Let $W\ge1$ be real. Let $J$ be a nonempty finite measurable state space with measurable singletons, $|J|\le W$, and

$$
W^{1/\lfloor d/8\rfloor}\le2^d.
$$

Use a [fixed-horizon Gaussian stream](../models/subsphere-tests-and-fixed-horizon-streams.md) of length $k b$ in $\mathbb R^d$, where $b=\lfloor d/16\rfloor$. An independent seed with arbitrary probability law $\rho$ selects the stream. For almost every seed, all transition atom maps are Borel measurable on the exact Gaussian row and label space and the ambient output probability measure of **every** terminal state is concentrated on unit vectors. The stream has no stop bit.

Take any natural $\ell\le k$, starting state $v\in J$, and an affine test $(V,a,r)$ with $\dim V=n\ge\lfloor(d+1)/2\rfloor+2\ell$, $a\perp V$, $r>0$, and $\|a\|^2+r^2=1$. Draw $u$ with normalized sphere law $\sigma_V$ on the unit sphere in $V$, and use signal $s=a+ru$. Start the suffix of length $\ell b$ at the point mass at $v$, with its step $t$ using original transition time $(k-\ell)b+t$, starting with $t=1$. Its rows are independent standard Gaussians, its labels are their exact inner products with $s$, and the terminal state uses the original output law. For $0<\varepsilon\le1/10$, let $P$ be the nonnegative lower integral of the mass of the angular success event $\arccos\langle y,s\rangle\le\varepsilon$ under $\sigma_V$ times the product of $\rho$ and the suffix row law. Then

$$
P\le\left(\frac{16(1000^{32})^{\ell}\varepsilon}{r}\right)^{2\lfloor d/32\rfloor}.
$$

There is no separate joint-success measurability assumption. The specified initial state is not a conditioning event in the original stream, and $\ell=0$ is allowed.

## Expansion

Isolate the affine simulation with unused Gaussian coordinates, its preservation of the Borel rules and estimate law, and the one-seed radius estimate with the dimension and width budgets. Separate the lower-integral seed step from any joint measurability statement.

## Depends on

- [Affine subsphere tests and fixed-horizon Gaussian streams](../models/subsphere-tests-and-fixed-horizon-streams.md)
- [Characterization of Borel rules](../borel-rules-iff.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Unit Sphere](../unit-sphere.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Characterization of unit output concentration](../unit-concentrated-iff.md)
- [Angular error](../angular-error.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Standard Gaussian measure via its density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-density-measure.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)

## Proof depends on

- [Suffix initial distribution](../suffix-initial.md)
- [Suffix transition](../suffix-transition.md)
- [Suffix output](../suffix-output.md)

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Affine.all_affine_full_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Estimates/AffinePrecision.lean#L263-L289).
- [Fixed stream, Borel rules, and suffix](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L237-L274); [exact proposition `AllAffineFullEstimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L303-L317).
