# Absolute continuity of labels given the actual rows and message

Let $d,m,r,q$ be integers with $m,r,q\ge 1$, $q\le r$ and $k=m+r<d-1$. Let $\sigma_d$ be normalized surface measure on the unit sphere $S^{d-1}\subset\mathbb R^d$ and $\gamma_j$ the law of $j$ independent standard Gaussian rows in $\mathbb R^d$.

Let $((S,W),X)$ have probability law $P$ on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$, where $\mathcal W$ is a countable measurable space with measurable singletons. Assume that $(S,X)$ has law $\nu\otimes\gamma_m$ for a probability $\nu$ on the sphere satisfying $\nu\le H\sigma_d$ for some real $H>0$.

Independently of $((S,W),X)$, take $Z$ with law $\gamma_r$. Concatenate $G=(X,Z)$ and put $Y=(\langle S,G_i\rangle)_{i=1}^k$.

Let $K((g,w),\cdot)$ be the conditional law of $Y$ obtained by disintegrating the law of $((G,W),Y)$ over its first coordinate. For almost every $(g,w)$ under the law of $(G,W)$, this conditional law is absolutely continuous with respect to Lebesgue measure on $\mathbb R^k$.

## Depends on

- [Uniform probability on the sphere](sphere-law.md)
- [Gaussian rows and noiseless labels](gaussian-projection-density-model.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Regular conditional distribution](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Absolute continuity of the joint actual-row observation law](joint-actual-row-observation-law.md)
- [Absolute continuity of conditional measures from a product reference](conditional-absolute-continuity-from-a-product-reference.md)

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.actual_conditional_label_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L180-L193) (Lean, revision `3344da59`).
- [Spherical probability, rows, labels and dimensions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L10-L46) and [experiment and observation map](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L13-L29).
- Related preprint: [*Replacing Gaussian observations in memory-constrained inference*, Lemma 2.3, p. 7, and Proposition 3.2, pp. 12–13](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=12) (27 September 2026). The preprint assumes finite message entropy; the Lean lemma does not.
