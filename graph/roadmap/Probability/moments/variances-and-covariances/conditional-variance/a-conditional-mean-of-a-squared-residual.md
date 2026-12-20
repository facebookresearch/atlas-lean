# A conditional mean of a squared residual

For a real function $X$ on a space with measure $μ$ and a conditioning σ-algebra, conditional variance is the conditional mean of $(X-m)^2$, where $m$ is the conditional mean of $X$ for the same σ-algebra. Mathlib uses zero if the conditioning σ-algebra is not contained in the ambient one, the trimmed measure is not σ-finite, or the residual is not square-integrable.

Source: Mathlib, [`ProbabilityTheory.condVar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/CondVar.lean#L41 "ProbabilityTheory.condVar").
