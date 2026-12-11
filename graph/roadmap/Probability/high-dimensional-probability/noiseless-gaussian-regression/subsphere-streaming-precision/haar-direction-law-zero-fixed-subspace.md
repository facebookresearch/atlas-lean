# Haar rotation from a nonzero subspace gives ambient sphere probability

If no subspace is fixed pointwise, the ambient Haar rotation of a uniform direction from any nonzero subspace is uniform on the ambient sphere.

Let $E$ be a nonzero finite-dimensional real inner-product space with its Borel measurable structure and let $N\subseteq E$ be a nonzero linear subspace. Write $\sigma_F$ for normalized sphere volume on the unit sphere of $F$, viewed as a measure on $E$. Draw $X\sim\sigma_N$ independently of $Q$, with $Q$ normalized Haar on the full orthogonal group of $E$. Then the law of $QX$ as a measure on $E$ equals $\sigma_E$.

There is no strict dimension gap between $N$ and $E$ in this boundary statement.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

None listed.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Mixture.directionLaw_bottom`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L313-L344); [application under positive dimension in `mixture_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L384-L391).
- [Ambient sphere law, normalized Haar and `directionLaw`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L325-L388).
