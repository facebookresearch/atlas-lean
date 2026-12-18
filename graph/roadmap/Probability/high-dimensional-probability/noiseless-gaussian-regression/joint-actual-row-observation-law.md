# Absolute continuity of the joint actual-row observation law

Let $d,m,r,q$ be integers with $m,r,q\ge 1$, $q\le r$ and $k=m+r<d-1$. Let $\sigma_d$ be normalized surface measure on the unit sphere $S^{d-1}\subset\mathbb R^d$ and $\gamma_j$ the law of $j$ independent standard Gaussian rows in $\mathbb R^d$.

Let $((S,W),X)$ have probability law $P$ on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$, where $\mathcal W$ is a countable measurable space with measurable singletons. Assume that $(S,X)$ has law $\nu\otimes\gamma_m$ for a probability $\nu$ on the sphere satisfying $\nu\le H\sigma_d$ for some real $H>0$.

Independently of $((S,W),X)$, take $Z$ with law $\gamma_r$. Concatenate $G=(X,Z)$ and put $Y=(\langle S,G_i\rangle)_{i=1}^k$. Then the law of $((G,W),Y)$ is absolutely continuous with respect to

$$
(\gamma_k\otimes\#_{\mathcal W})\otimes\lambda^k,
$$

where $\#_{\mathcal W}$ is counting measure and $\lambda^k$ is Lebesgue measure on $\mathbb R^k$.

## Depends on

- [Uniform probability on the sphere](sphere-law.md)
- [Gaussian rows and noiseless labels](gaussian-projection-density-model.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Counting measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)

## Proof depends on

- [Joint law of the concatenated rows and the signal](signal-and-concatenated-gaussian-rows.md)
- [Ball growth for a measure dominated by spherical probability](dominated-sphere-ball-growth.md)
- [Absolute continuity of Gaussian projections under two ball bounds](gaussian-label-law-under-ball-growth.md)
- [Absolute continuity of a joint image from its sections](fiberwise-absolute-continuity-of-pushforwards.md)
- [Adjoining a countable message preserves absolute continuity](absolute-continuity-with-a-countable-message.md)
- [Measurability of the observation map](measurable-observe.md)
- [Mass of an observation event](observation-law-apply.md)

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.actualObservation_ac`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L85-L123) (Lean, revision `3344da59`).
- [Spherical probability, rows, labels and dimensions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L10-L46) and [experiment and observation map](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L13-L29).
