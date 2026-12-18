# Joint law of the concatenated rows and the signal

Let $d,m,r$ be nonnegative integers, $S^{d-1}$ the unit sphere in $\mathbb R^d$ and $\mathcal W$ a measurable space. Write $\gamma_j$ for the law of $j$ independent standard Gaussian vectors in $\mathbb R^d$, with the empty array for $j=0$.

Let $((S,W),X)$ have probability law $P$ on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$. Suppose $(S,X)$ has law $\nu\otimes\gamma_m$ for a probability $\nu$ on the sphere. The probability hypothesis excludes $d=0$, when the sphere is empty.

Take $Z$ with law $\gamma_r$ independently of $((S,W),X)$, and concatenate the rows in the order $G=(X,Z)$. Then $(G,S)$ has law $\gamma_{m+r}\otimes\nu$.

## Depends on

- [Unit sphere](unit-sphere.md)
- [Gaussian rows and noiseless labels](gaussian-projection-density-model.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Measurability of row concatenation](measurable-join-rows.md)
- Concatenation of two independent arrays with the same coordinate law (`map_append_pi`).

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.map_actualRowsSignal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L47-L83) (Lean, revision `3344da59`).
- [Product experiment and row concatenation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L13-L24) and [concatenation of product measures](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L99-L119).
