# Lemma 20, inequality (E1), for buyers given by revenue curves, with Lemmas 21 and 22 proved

**Lemma 20, inequality (E1), for buyers given by revenue curves, with Lemmas 21 and 22
proved.** Under the hypotheses of `lemma20_E1_curves` without the Lemma 21 tails, assume instead: a
price `ū` with `1 < ū ≤ γ̄`, a cutoff `φ ∈ [1, ū]` and a value `F ∈ (0, 1]` with
`ln(1 + ū (1 - F) / F) ≤ ∆` and `∫_φ^γ (1 - D) ≤ (ū - φ)(1 - F)`, and for every `y ∈ [1, φ)` a price
`p ∈ [v*, γ̄]`, a point `φ' ∈ [y, γ]` and values `F_p ∈ (0, 1]`,
`F̄_p = p F_p / (p e^{-∆} + (p - 1) F_p (1 - e^{-∆}))` with `(γ - y) - (p - y)(1 - F_p) ≤ ∫_y^γ D`,
`D̄ ≤ F̄_p` on `(y, φ')`, `∫_{φ'}^γ D̄ ≤ (γ - φ') - (p - φ')(1 - F̄_p)` and
`R(γ) + ln(1 + p (1 - F_p) / F_p) ≤ R(p) - δ*`, where `D = virtualCDF r` and `D̄ = virtualCDF r̄`.
Then, for `d = ∏_{i ∈ s} virtualCDF (ρ i)`,

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

The Lemma 21 tails are proved by `integral_update_tail_nonneg`, with inequality (8) at each `p` from
`le_slack_of_diminish`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). The data above are those of the proof of Lemma 21 (Appendix I): there they are derived from DIMINISH (Lemma 16, `ū` the new support top) and Main Lemma 4; here they are hypotheses, as are the properties of `r̄` listed in `lemma20_E1_curves`. This is (E1) for one process of one iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to (E1), and the other processes, are not formalized here.
