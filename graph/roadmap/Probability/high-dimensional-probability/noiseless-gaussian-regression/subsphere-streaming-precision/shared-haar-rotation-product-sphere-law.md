# Shared complementary rotation preserves the joint sphere law

Applying one independent complementary Haar rotation to any finite family of independent ambient sphere draws preserves their product law.

Let $E$ be a nonzero finite-dimensional real inner-product space with its Borel measurable structure, and let $V\subseteq E$ be any linear subspace. Write $\sigma_E$ for normalized sphere volume, viewed as a measure on $E$. For any natural $t$, take independent samples $X_i\sim\sigma_E$ for $i=1,\ldots,t$. Independently draw one orthogonal transformation $Q$ of $V^\perp$ from normalized Haar probability. Let $\widetilde Q$ be the identity on $V$ and $Q$ on $V^\perp$. Then

$$
\operatorname{Law}\bigl((\widetilde Q X_i)_{i=1}^t\bigr)=\bigotimes_{i=1}^t\sigma_E
$$

as measures on $E^t$. The same $Q$ is used at every coordinate. This boundary law assumes that the sampling subspace is all of $E$; it does not assert a product law for arbitrary proper sampling subspaces. The case $t=0$ is included.

## Expansion

State the result the pinned proof uses that is still to be stated on a page: the normalized sphere law is carried to the normalized sphere law along any linear isometry between finite-dimensional real inner-product spaces, [`ambientSphereLaw_transport`, `Mixture/Domination.lean`, lines 296–306](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L296-L306), which rests on [`Polar.sphereMap_preserving`, `Geometry/Integration.lean`, lines 153–185](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Geometry/Integration.lean#L153-L185). The rest of the pinned proof uses Mathlib's `measurePreserving_pi`, for products of measure-preserving maps, and `lintegral_prod`, for a lower integral against a product measure.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

The result still to be stated on a page is named under Expansion.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Mixture.directionJointLaw_top`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L354-L373); [application under positive dimension in `mixture_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L384-L394).
- [One shared rotation in the definition of `directionJointLaw`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L390-L393).
