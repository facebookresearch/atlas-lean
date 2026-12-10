# Inhomogeneous Minimum

The **inhomogeneous minimum** of a real positive definite `g × g` matrix `Y`:
`μ(Y) = sup_{x ∈ ℝ^g} ψ_Y(x)` is the supremum over real vectors `x` of the distance `ψ_Y(x)`
to the lattice `ℤ^g` (`Matrix.PosDef.intLatticeDist`). It is written as `⨆ x, ψ_Y(x)` in `ℝ`,
and it is finite (`Matrix.PosDef.inhomogeneousMinimum_le_sqrt`).

## Sources

- P. Autissier, *Un lemme matriciel effectif*, arXiv:1104.5644, version 1, §2, Définitions, p. 3.
