# Positive cube density at a typical projected target

Let $d,k$ be natural numbers and let $\rho$ be a finite measure on the unit sphere of $\mathbb R^d$. For $\rho$-almost every sphere point $s$ and then for almost every array $G$ of $k$ independent standard Gaussian rows,

$$
D_{1/j}(\rho;G,Gs)\longrightarrow D_*(\rho;G,Gs),
\qquad 0<D_*(\rho;G,Gs).
$$

The index $j$ runs through the positive integers. Convergence and strict positivity are in the extended nonnegative reals. The assertion permits $D_*=\infty$, and makes no absolute-continuity or growth assumption on $\rho$. It is an assertion about $\rho$-typical signals, not about Lebesgue-almost-every label at a fixed matrix. Neither finite positive density nor convergence to the real-limit-or-zero candidate $D_0$ is asserted here.

## Depends on

- [Noiseless Gaussian row and label density models](../../gaussian-projection-density-model.md)
- [Lower limit of the reciprocal-radius cube averages](extended-cube-density.md)

## Proof depends on

The needed Besicovitch differentiation theorem for the Radon–Nikodym derivative is cited below; the expansion records the missing prerequisite.

## Expansion

Record the differentiation of Lebesgue measure relative to the projected finite law, and the inversion step giving a positive limit at points typical for that law. Then link the joint measurability needed to interchange the two almost-everywhere assertions. The fixed-array result to break down is `ae_cube_tendsto_positive`.

## Sources

- [`OAI.CurrentProjection.ae_target_cube_limit`, `Density.lean`, lines 451–460](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Density.lean#L451-L460), and the fixed-array lemma `ae_cube_tendsto_positive` beginning at line 306. The Lean result allows arbitrary finite $\rho$ and an extended-valued density; the preprint's Theorem 3.1 identifies a finite density under further hypotheses.
- [`Besicovitch.ae_tendsto_rnDeriv`, Mathlib at `d13f23b7`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L1078-L1084), the differentiation result used at `Density.lean:315`.
