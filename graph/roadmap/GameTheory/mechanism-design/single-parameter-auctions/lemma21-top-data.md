# Cap-level upper-bound triple for Lemma 21

For `r` concave on `[0, 1]` with `r(0) ≥ 0`,
price upper bound `r(x) ≤ Uo * x` on `[0, 1]`, `q ∈ (0, 1)` with `1 ≤ rightSlope r u` on `(0,
q)`, and `D ≥ 0` (neither continuity nor `Uo > 1` is assumed): `1 ≤ topVirtual r ≤ Uo`,
`pricingPotential (fun _ => 1) Uo ≤ D`, and `∫ x in topVirtual r..γ, (1 - virtualCDF r x) ≤ (Uo
- topVirtual r) * (1 - 1)` for every `γ : ℝ`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.5 and Appendix I (Lemma 21 / Lemma 37; this cap-level triple with `Fu = 1` and price upper bound `Uo` is derived here).
