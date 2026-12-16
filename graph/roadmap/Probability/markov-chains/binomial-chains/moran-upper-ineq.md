# Moran's upper inequality

For `0 < α ≤ 1` and `0 ≤ u ≤ 1`,
`(α + (1 - α) u) e^{-2(1-α) u / α} ≤ α + (e^{-2(1-α)/α} - α) u`. Dividing by the positive factor
`α + (1 - α) u = u + α (1 - u)`, it says `θ^u ≤ 1 - (1 - θ) u / (u + α (1 - u))` for
`θ = e^{-2(1-α)/α}`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, proof of Lemma 1 (Section 5.1), which takes the inequality and the constant `θ` from P. A. P. Moran, J. Austral. Math. Soc. 1 (1960), 485–491. Derived here from the convexity of `t ↦ t e^{-2t/α}` on `[α, ∞)` (`Real.convexOn_mul_exp_neg_mul`) between `α` and `1`.
