# Geometric tail bound

For a geometric majorant `m` on `Fin d` with bound `M` and radii
`R_i`, a box `b : Fin d → ℚ≥0` and truncation orders `N : Fin d → ℕ`, the tail bound is the rational
number `M · (∑ i, q_i ^ N_i) · ∏ i, (1 - q_i)⁻¹`, where `q_i = b_i / R_i`. The number is defined for
every box. For the truncation estimate, see `MvPowerSeries.abs_geometricSum_sub_rectangularSum_le`.
