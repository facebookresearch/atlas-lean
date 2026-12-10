# Int Lattice Dist

The **distance to the integer lattice** for a positive definite matrix. Let `Y` be a real
symmetric positive definite `g × g` matrix. Give `ℝ^g` the euclidean norm `‖x‖_Y = √(ᵗx Y x)`
and put, for `x ∈ ℝ^g`, `ψ_Y(x) = min_{m ∈ ℤ^g} ‖x - m‖_Y`, the distance from `x` to the lattice
`ℤ^g` for this norm. The minimum is attained, as `ℤ^g` is discrete in `ℝ^g`
(`Matrix.PosDef.exists_intLatticeDist_eq`), and `ψ_Y` is continuous
(`Matrix.PosDef.continuous_intLatticeDist`) and `ℤ^g`-periodic
(`Matrix.PosDef.intLatticeDist_add_intCast`). The definition takes the infimum
`⨅ m, ‖x - m‖_Y` in `ℝ`, for every `g`, `g = 0` included.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, Math. Z. 273 (2013), 355–361, read in the version arXiv:1104.5644, version 1, §2, Définitions, p. 3.
