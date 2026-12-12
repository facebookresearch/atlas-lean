# Moran's lower inequality

For `γ ≤ 1` and `0 ≤ u ≤ 1`,
`γ + (e^{-2(1-γ)} - γ) u ≤ (γ + (1 - γ) u) e^{-2(1-γ) u}`. When moreover `γ > 0`, the factor
`γ + (1 - γ) u = u + γ (1 - u)` is positive, and dividing by it gives
`1 - (1 - ρ) u / (u + γ (1 - u)) ≤ ρ^u` for `ρ = e^{-2(1-γ)}`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, proof of Lemma 1 (Section 5.1), which takes the inequality and the constant `ρ` from P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491. Derived here from the concavity of `t ↦ t e^{-2t}` on `(-∞, 1]` (`Real.concaveOn_mul_exp_neg_mul`) between `γ` and `1`.
