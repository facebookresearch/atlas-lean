# Balanced theta ratios are invariant under $z \mapsto z + \tau$

For `a b : Fin d → ℂ` with
`∑ i, a i - ∑ i, b i` an integer and all `z, τ`, the value of
`(∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ` is unchanged when `z` is replaced
by `z + τ` (with Lean's convention `x / 0 = 0`, at every `z`). Together with
`jacobiTheta₂_prod_div_prod_add_left`, the ratio is invariant under translation by `ℤ + ℤτ`.
