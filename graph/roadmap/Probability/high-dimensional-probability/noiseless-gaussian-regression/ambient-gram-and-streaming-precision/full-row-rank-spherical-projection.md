# Full-row-rank projections of spherical measures are absolutely continuous

Let $d,m$ be natural numbers with $d\ge2$ and $m<d$. Let $A:\mathbb R^d\to\mathbb R^m$ be linear with $m$ linearly independent rows. For any Borel measure $\mu$ with $\mu\ll\sigma_d$, normalized sphere measure viewed on $\mathbb R^d$, the pushforward $A_\#\mu$ is absolutely continuous with respect to Lebesgue measure on $\mathbb R^m$. This holds for every such $A$, not merely for Gaussian-almost every array, and uses neither a separate finiteness assumption nor an ambient ball growth bound. The case $m=0$ uses an empty row family and the one-point label space.

## Depends on

- [Sphere Law](../sphere-law.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Dimension of the orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)
- [Lebesgue measure under an invertible affine map](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md)

## Expansion

Separate the null-set estimate for the orthogonal projection of sphere measure onto a subspace with nontrivial orthogonal complement. Record the row-span coordinate isomorphism and the preservation of the Haar measure class under that isomorphism. The relevant source lemmas are `orthogonal_normalized_preimage_null`, `sphere_projection_ac`, and `sphere_rows_ac`.

## Sources

- [Orthogonal projection of the normalized Gaussian/sphere law](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SphericalProjection.lean#L93-L158)
- [Row coordinates and `spherical_projection_ac`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SphericalProjection.lean#L159-L219)
- [Lemma A.2, pp. 27–28, which states the finite nonnegative measure case](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=27) (accompanying preprint, 27 September 2026).
