# The linear forms estimate

**The linear forms estimate** (Conlon–Fox–Zhao, Proposition 8.3; Tao 2006). Let `L` be a
system of `m` integer linear forms in `t` variables with `NoProportionalForms L`: every row is
nonzero (`∀ j, ∃ r, L j r ≠ 0`) and no two rows are proportional. For every `ε > 0` there is `w₀`
such that for every `w ≥ w₀` there is `R₀ ≥ exp 1` such that for every `R ≥ R₀`, every family of
shifts `b` with `Nat.Coprime (b j).natAbs (primorial w)` for every `j`, and every box
`B = ∏_r [a_r, a_r + S_r)` with `R ^ (10 m + 1) ≤ S_r` for every `r`, the average over `B` of
`∏_j φ(W) / (W c_χ log R) * Λ_{χ, R}(W L_j(x) + b_j) ^ 2` is within `ε` of `1`, where
`W = primorial w`.
