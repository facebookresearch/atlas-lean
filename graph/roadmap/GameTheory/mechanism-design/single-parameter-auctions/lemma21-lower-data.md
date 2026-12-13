# Pointwise lower comparison witnesses for Lemma 21.2

Let `r, rb` be concave and
continuous on `[0, 1]` with `r(0) = rb(0) = 0`, `r(x) ≤ Uo * x` on `[0, 1]`, `r` maximized at
`sellQuantile r v ∈ (0, 1)` with `r (sellQuantile r v) = v * sellQuantile r v`, `vs ≤ v`, `Uo ≤
γ' < γ`, and `rightSlope rb u ≤ γ` on `(0, 1)`. Write `s(p) = sellQuantile r p`, `H(p, F) = p *
F / (p * exp (-D) + (p - 1) * F * (1 - exp (-D)))`, and `Fp'(p) = H(p, 1 - s(p))`. Assume the
closed-interval link `1 - Fp'(p) ≤ sellQuantile rb p` and slack `R γ + log (1 + p * s(p) / (1 -
s(p))) ≤ R p - δs` on `[v, Uo]`. Then for every `y ∈ [1, topVirtual r)` there exist witnesses
`p, φ', Fp, Fp'` with `vs ≤ p ≤ γ'`, `y ≤ φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = H(p, Fp)`, `(γ - y) - (p
- y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x`, `virtualCDF rb x ≤ Fp'` for `y < x < φ'`, `∫ x
in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p * (1 - Fp) /
Fp) ≤ R p - δs`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 and Appendix I, Analysis II (Lemma 21.2); this explicit four-witness construction with `φ' = y` and assumed `[v, Uo]` link/slack is derived here.
