# Weighted (E1) integral inequality with Lemma 21.2 discharged

Under the iteration,
other-buyer, old-buyer, selection (`1 ≤ exp (-D) * (1 + q / odds r q)` on `[v, ub)`), assumed
beyond-cutoff potential (`pricingPotential ≤ D` on `[ub, Uo]`), all-price slack on `[v, Uo]`,
and `Uo ≤ γ'` hypotheses, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, (∏ i ∈
s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (diminishCurve r D ub) x *
exp (-Q γ'))`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3 (Algorithm 2 SUBROUTINE) and §5.5 (Lemma 20 (E1) and Lemma 21); this conditional curve-level form with assumed beyond-cutoff potential and `[v, Uo]` slack is derived here.
