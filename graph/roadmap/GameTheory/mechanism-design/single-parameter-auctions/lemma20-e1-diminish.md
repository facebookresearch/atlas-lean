# Conditional (E1) inequality for one actual DIMINISH step

Buyer `k` moves from
continuous concave `r` (`r(0) = 0`) to `diminishCurve r D U`. `diminishBuyer_data` supplies the
new-curve structural invariants, while the iteration data (`hvs` .. `hslack`), other-buyer data
(`hρ1` .. `hκ`), old-buyer invariants (`hmax`, `hC1`, `htop`, `hF`, `hlin`, `hrev`),
positive-denominator conditions (`hpot`, `hl`), support-top triple (`hu'` .. `hML4_u`), and
pointwise/integral lower comparison data on `diminishCurve r D U` (`hlower`) are taken as
hypotheses. Assume also `1 < v < U ≤ γ` and `lam > 0`. Put `rb = diminishCurve r D U`. With
`W(x) = ∏ i ∈ s, virtualCDF (ρ i) x`, the conclusion is `∫ x in γ'..γ, (exp (-Q x) - exp (-Q
γ')) ≤ ∫ x in 1..γ, W(x) * (virtualCDF r x * exp (-Q γ) - virtualCDF rb x * exp (-Q γ'))`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 (Lemma 20, inequality (E1); this conditional curve formulation with explicit `hlower` witness input is derived here).
