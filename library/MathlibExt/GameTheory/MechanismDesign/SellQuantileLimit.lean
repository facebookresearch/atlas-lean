/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform

@[expose] public section

/-! # Selling probabilities: locality and upper semicontinuity

For a revenue curve `r` on `[0, 1]` with `r(0) ≥ 0`, `sellQuantile r p` is the supremum of the
quantiles `q ∈ [0, 1]` with `p q ≤ r(q)`. For an arbitrary curve the supremum need not be attained;
for `r` continuous on `[0, 1]` it is (`sellQuantile_mem`), so it is then the largest such quantile.
For a continuous concave curve it is the probability that a value drawn from `valueLaw r` is at
least `p` (`valueLaw_real_Iio`); ties count as sales.

* `sellQuantile_eq_of_eqOn_Icc` (locality): if `s ≥ r` on `[0, 1]` and `s = r` on `[q₀, 1]`,
  every price `p` with `sellQuantile r p ≥ q₀` has the same selling quantile under `s`;
  `real_Iio_valueLaw_eq_of_eqOn_Icc` states it for the value laws. Raising a curve on quantiles
  below `q₀` changes anonymous pricing only at prices whose selling quantile is below `q₀`.
* `eventually_sellQuantile_lt_add` (upper semicontinuity): if continuous curves `Rₙ → r`
  uniformly on `[0, 1]` and prices `Pₙ → p`, then for every `ε > 0` eventually
  `sellQuantile Rₙ Pₙ < sellQuantile r p + ε`: the limit superior along the sequence is at most
  the value at the limit, which may be strictly larger. No density or atom assumption is made;
  `eventually_real_Iio_valueLaw_gt_sub` states it for the value laws.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (Case I.1, the one-step argument).
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r s : ℝ → ℝ}

/-- **Locality.** If `s ≥ r` on `[0, 1]` agrees with `r` on `[q₀, 1]` and `r(0) ≥ 0`, every price
`p` with `sellQuantile r p ≥ q₀` has `sellQuantile s p = sellQuantile r p`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 motivates a local
curve change. This statement about selling quantiles or refusal probabilities is a derivation,
not a joint curve-and-price limit theorem stated by the paper. -/
theorem sellQuantile_eq_of_eqOn_Icc (h0 : 0 ≤ r 0)
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {q₀ : ℝ} (heq : ∀ q ∈ Icc q₀ 1, s q = r q) {p : ℝ}
    (hp : q₀ ≤ sellQuantile r p) : sellQuantile s p = sellQuantile r p := by
  have hs0 : 0 ≤ s 0 := h0.trans (hle 0 ⟨le_rfl, zero_le_one⟩)
  apply le_antisymm
  · refine csSup_le ⟨0, zero_mem_sellSet hs0 p⟩ fun q hq => ?_
    by_contra hlt
    push Not at hlt
    have hqr : q ∈ sellSet r p := ⟨hq.1, by
      rw [← heq q ⟨hp.trans hlt.le, hq.1.2⟩]; exact hq.2⟩
    exact absurd (le_csSup (bddAbove_sellSet p) hqr) (not_le.mpr hlt)
  · exact sellQuantile_mono h0 hle p

/-- **Locality for the value laws.** Under the hypotheses of `sellQuantile_eq_of_eqOn_Icc`, with
`r` and `s` continuous and concave on `[0, 1]`, the laws `valueLaw r` and `valueLaw s` put the same
mass below `p`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 motivates a local
curve change. This statement about selling quantiles or refusal probabilities is a derivation,
not a joint curve-and-price limit theorem stated by the paper. -/
theorem real_Iio_valueLaw_eq_of_eqOn_Icc (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) (hs : ConcaveOn ℝ (Icc 0 1) s)
    (hsc : ContinuousOn s (Icc 0 1)) (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {q₀ : ℝ}
    (heq : ∀ q ∈ Icc q₀ 1, s q = r q) {p : ℝ} (hp : q₀ ≤ sellQuantile r p) :
    (valueLaw s).real (Iio p) = (valueLaw r).real (Iio p) := by
  have hs0 : 0 ≤ s 0 := h0.trans (hle 0 ⟨le_rfl, zero_le_one⟩)
  rw [valueLaw_real_Iio hs hsc hs0, valueLaw_real_Iio hr hc h0,
    sellQuantile_eq_of_eqOn_Icc h0 hle heq hp]

/-- **Upper semicontinuity of the selling quantile.** Let `r` be continuous on `[0, 1]` with
`r(0) ≥ 0`, let continuous curves `Rₙ` with `Rₙ(0) ≥ 0` converge to `r` uniformly on `[0, 1]`, and
let prices `Pₙ → p`. For every `ε > 0`, eventually `sellQuantile Rₙ Pₙ < sellQuantile r p + ε`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 motivates a local
curve change. This statement about selling quantiles or refusal probabilities is a derivation,
not a joint curve-and-price limit theorem stated by the paper. -/
theorem eventually_sellQuantile_lt_add {ι : Type*} {l : Filter ι} {R : ι → ℝ → ℝ} {P : ι → ℝ}
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0)
    (hR : ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n q - r q| < ε) {p : ℝ}
    (hP : Tendsto P l (𝓝 p)) (hR0 : ∀ n, 0 ≤ R n 0) (hRc : ∀ n, ContinuousOn (R n) (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, sellQuantile (R n) (P n) < sellQuantile r p + ε := by
  set σ := sellQuantile r p
  by_cases h1 : 1 < σ + ε
  · exact Eventually.of_forall fun n => lt_of_le_of_lt
      (csSup_le ⟨0, zero_mem_sellSet (hR0 n) _⟩ fun q hq => hq.1.2) h1
  push Not at h1
  -- on `K = [σ + ε, 1]` the gap `r q - p q` is negative, hence at most `-η`
  set K := Icc (σ + ε) 1
  have hσ0 : 0 ≤ σ := (sellQuantile_mem hc h0 p).1.1
  have hK : K ⊆ Icc 0 1 := fun q hq => ⟨by linarith [hq.1], hq.2⟩
  have hneg : ∀ q ∈ K, r q - p * q < 0 := by
    intro q hq
    by_contra hge
    push Not at hge
    have := le_csSup (bddAbove_sellSet p) (⟨hK hq, by linarith⟩ : q ∈ sellSet r p)
    have hq1 : σ + ε ≤ q := hq.1
    have : q ≤ σ := this
    linarith
  obtain ⟨q₁, hq₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h1)
    ((hc.mono hK).sub (continuousOn_const.mul continuousOn_id))
  set η := -(r q₁ - p * q₁)
  have hη : 0 < η := by simp only [η]; linarith [hneg q₁ hq₁]
  have hbound : ∀ q ∈ K, r q - p * q ≤ -η := fun q hq => by
    have h := hmax hq
    simp only [mem_ofPred_eq] at h
    simp only [η, neg_neg]
    exact h
  filter_upwards [hR (η / 3) (by linarith), hP.eventually (Metric.ball_mem_nhds p
    (by linarith : (0 : ℝ) < η / 3))] with n hn hpn
  rw [Real.dist_eq] at hpn
  -- no quantile in `K` sells at `P n` under `R n`
  by_contra hge
  push Not at hge
  set sn := sellQuantile (R n) (P n)
  have hmem : sn ∈ sellSet (R n) (P n) := sellQuantile_mem (hRc n) (hR0 n) (P n)
  have hsnK : sn ∈ K := ⟨hge, hmem.1.2⟩
  have h1' := hn sn hmem.1
  have h2 := hbound sn hsnK
  have h3 : |P n * sn - p * sn| ≤ η / 3 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hmem.1.1]
    nlinarith [hmem.1.2, abs_nonneg (P n - p)]
  have := hmem.2
  rw [abs_lt] at h1'
  rw [abs_le] at h3
  linarith

/-- **Lower semicontinuity of strict refusal probability.** Under the hypotheses of
`eventually_sellQuantile_lt_add`, with every curve concave on `[0, 1]`, eventually
`valueLaw Rₙ` puts mass more than `(valueLaw r).real (Iio p) - ε` below `Pₙ`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 motivates a local
curve change. This statement about selling quantiles or refusal probabilities is a derivation,
not a joint curve-and-price limit theorem stated by the paper. -/
theorem eventually_real_Iio_valueLaw_gt_sub {ι : Type*} {l : Filter ι} {R : ι → ℝ → ℝ}
    {P : ι → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0)
    (hR : ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ Icc (0 : ℝ) 1, |R n q - r q| < ε) {p : ℝ}
    (hP : Tendsto P l (𝓝 p)) (hRr : ∀ n, ConcaveOn ℝ (Icc 0 1) (R n)) (hR0 : ∀ n, 0 ≤ R n 0)
    (hRc : ∀ n, ContinuousOn (R n) (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, (valueLaw r).real (Iio p) - ε < (valueLaw (R n)).real (Iio (P n)) := by
  filter_upwards [eventually_sellQuantile_lt_add hc h0 hR hP hR0 hRc hε] with n hn
  rw [valueLaw_real_Iio hr hc h0, valueLaw_real_Iio (hRr n) (hRc n) (hR0 n)]
  linarith

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
