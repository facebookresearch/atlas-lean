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

- [Mixed Gaussian moments of smoothed and exact projection densities](mixed-projection-density-moments.md), only the positive-radius bound at every signal.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Measurability of the label map](measurable-row-labels.md)
- [Mass of a label event](label-law-apply.md)
- Differentiation of Lebesgue measure relative to the label law on closed cubes (`Besicovitch.ae_tendsto_rnDeriv`).

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.ae_labelLaw_ac_of_growth`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L194-L204) (Lean, revision `3344da59`).
- [Rows, local growth and dimensions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Basic.lean#L10-L46), [label law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L275-L276), [mixed moment and finiteness for the lower limit of cube averages](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L401-L449) and [differentiation at a typical label](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L153-L185).
- Mathlib, [differentiation of locally finite measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L1072-L1081).
