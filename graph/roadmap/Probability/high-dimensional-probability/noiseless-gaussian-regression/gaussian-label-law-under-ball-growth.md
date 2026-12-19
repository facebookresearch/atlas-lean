# Absolute continuity of Gaussian projections under two ball bounds

Let $d,m,r,q$ be integers with $m,r,q\ge 1$, $q\le r$ and $k=m+r<d-1$. Let $\rho$ be a finite measure on the Euclidean unit sphere $S^{d-1}\subset\mathbb R^d$. Suppose there are real $B,D>0$ such that, for every $z\in\mathbb R^d$ and every real $t>0$,

$$
\rho\{s\in S^{d-1}:\|s-z\|_2\le t\}\le \min\{Bt^k,Dt^{d-1}\}.
$$

Write $\gamma_k$ for the law of $k$ independent standard Gaussian vectors in $\mathbb R^d$. For $\gamma_k$-almost every row array $g$, the image of $\rho$ under $s\mapsto (\langle s,g_i\rangle)_{i=1}^k$ is absolutely continuous with respect to Lebesgue measure on $\mathbb R^k$.

## Depends on

- [Unit sphere](unit-sphere.md)
- [Gaussian rows and noiseless labels](gaussian-projection-density-model.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- The mixed moment bound for closed cube averages at every fixed signal and every positive radius (`mixed_cube_moment`), with the explicit constant $9$ in the exponential.
- The mixed moment bound for the lower limit along reciprocal radii (`extended_mixed_moment`) and its almost-sure finiteness at each fixed signal (`extended_ae_finite`).
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Measurability of the label map](measurable-row-labels.md)
- [Mass of a label event](label-law-apply.md)
- Differentiation of Lebesgue measure relative to the label law on closed cubes (`Besicovitch.ae_tendsto_rnDeriv`).
- [Exchanging two almost-everywhere quantifiers](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/exchange-almost-everywhere-quantifiers.md): the two measures are the signal measure $\rho$ and the row law $\gamma_k$. The event is finiteness of the lower limit of cube averages at the signal's label.
- [Almost-everywhere properties under a pushforward](../../../MeasureTheory/measures/measures-and-countable-additivity/almost-everywhere-under-a-pushforward.md): for fixed $g$, transfer finiteness to the label law $\eta_g$, the image of $\rho$ under $s\mapsto (\langle s,g_i\rangle)_{i=1}^k$.
- Identification of the lower limit with $1/h_g$ at $\eta_g$-almost every label (`extended_eq_inverse_rnDeriv`). Here $h_g$ is the density of the absolutely continuous part of Lebesgue measure relative to $\eta_g$, with $1/0=+\infty$.
- [Almost-everywhere transfer where the density is nonzero](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/transfer-where-the-density-is-nonzero.md): the required nonvanishing is $h_g\ne 0$ almost everywhere for $\eta_g$, not for Lebesgue measure.
- [Absolute continuity and transfer of almost-everywhere properties](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/absolute-continuity-and-almost-everywhere-transfer.md).

## Expansion

Give the positive-radius estimate, the lower-limit estimate and fixed-signal finiteness separate proof links. The positive-radius estimate uses independent blocks of $m$ and $r$ rows, with the integral over the $r$ rows inside the $q$th power. No assertion about exact densities is needed.

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.ae_labelLaw_ac_of_growth`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L194-L204) (Lean, revision `3344da59`).
- [Rows, local growth and dimensions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L10-L46), [label law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L275-L276), [mixed moment and finiteness for the lower limit of cube averages](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L401-L449) and [differentiation at a typical label](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L153-L185).
- Mathlib, [differentiation of locally finite measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L1072-L1081).
- [Positive-radius mixed cube moment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L72-L84), [lower limit and its measurability](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L224-L230) and [measurability at the signal label](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L187-L192).
