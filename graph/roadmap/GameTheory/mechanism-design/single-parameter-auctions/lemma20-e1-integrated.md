# Lemma 20, inequality (E1), with Lemma 22 proved

Let `1 < v* ≤ v ≤ γ*`, `1 < γ̄ < γ ≤ γ*`,
`R(γ̄) = R(γ) + ∆`, `0 ≤ ∆ ≤ ∆*` with `∆* = (v* - 1) / (3 γ*²) · κ · δ*`, `0 < κ ≤ 1`,
`0 < δ* ≤ 1/2`, and `q ∈ [0, 1)` with `R(γ) + ln(1 + v q / (1 - q)) ≤ R(v) - δ*`; let
`1 - q̄ = diminishCDF ∆ v (1 - q)`. Let `d`, `D`, `D̄` satisfy the hypotheses of
`lemma20_E1_of_lemmas` other than Lemma 22: `d` nondecreasing on `[1, γ]` with `κ ≤ d(1)`, `D` and
`D̄` integrable on `(1, γ]` with `∫₁^γ D = γ - 1 + q - v q` and `∫₁^γ D̄ = γ - 1 + q̄ - v q̄`, and
the Lemma 21 tails. Then

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

Lemma 22 at `p = v` is proved by `le_slack_of_diminish`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). In the paper `v` and `q` are buyer `k`'s monopoly price and quantile, `v*`, `γ*`, `δ*`, `κ*` and `∆*` are the fixed parameters of Algorithm 1 (Lemma 13), `q̄` is the monopoly quantile after DIMINISH, and the single-buyer slack at `v` is derived from the total-potential slack of Main Lemma 2; here these are hypotheses, and `κ` is any number in `(0, 1]` with `κ ≤ d(1)`. This is (E1) for one process of one iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to (E1), and the other processes, are not formalized here.
