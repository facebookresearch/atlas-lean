# Haar rotation from a nonzero subspace gives ambient sphere probability

If no subspace is fixed pointwise, the ambient Haar rotation of a uniform direction from any nonzero subspace is uniform on the ambient sphere.

Let $E$ be a nonzero finite-dimensional real inner-product space with its Borel measurable structure and let $N\subseteq E$ be a nonzero linear subspace. Write $\sigma_F$ for normalized sphere volume on the unit sphere of $F$, viewed as a measure on $E$. Draw $X\sim\sigma_N$ independently of $Q$, with $Q$ normalized Haar on the full orthogonal group of $E$. Then the law of $QX$ as a measure on $E$ equals $\sigma_E$.

There is no strict dimension gap between $N$ and $E$ in this boundary statement.

## Expansion

State three results the pinned proof uses, each still to be stated on a page:

- the normalized sphere law is invariant under linear isometries: [`SubsphereRegression.ambientSphereLaw_isometry`, `Regression/Spheres.lean`, lines 223–241](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Regression/Spheres.lean#L223-L241), and, between two spaces, [`ambientSphereLaw_transport`, `Mixture/Domination.lean`, lines 296–306](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L296-L306), which rests on [`Polar.sphereMap_preserving`, `Geometry/Integration.lean`, lines 153–185](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Geometry/Integration.lean#L153-L185);
- the orthogonal group of $E$ acts transitively on each sphere about the origin, by reflections: [`exists_act`, `Mixture/Haar.lean`, lines 37–42](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Haar.lean#L37-L42);
- a normalized-Haar orthogonal applied to a fixed unit vector has the normalized sphere law: [`haar_eval_preserving`, `Mixture/Haar.lean`, lines 73–89](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Haar.lean#L73-L89), through `haar_integral_independent` (lines 46–53), which uses right invariance of Haar measure, and `haar_eval_integral` (lines 55–71).

The pinned proof combines them through [`block_bottom_haar`, `Mixture/Domination.lean`, lines 317–328](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L317-L328).

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

The results still to be stated on pages are named under Expansion.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Mixture.directionLaw_bottom`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L313-L344); [application under positive dimension in `mixture_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L384-L391).
- [Ambient sphere law, normalized Haar and `directionLaw`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L325-L388).
