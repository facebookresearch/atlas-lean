/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WaldErrorRateThresholdBounds
import Mathlib.Probability.Distributions.Bernoulli

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.WaldErrorRateThresholdBoundsWanted
open scoped ENNReal

private noncomputable def p₀ : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable def p₁ : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩

private noncomputable def coin (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p

private instance (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  unfold coin
  infer_instance

private theorem coin_singleton (p : unitInterval) (x : Bool) :
    (coin p).real {x} = if x then (p : ℝ) else 1 - (p : ℝ) := by
  classical
  cases x <;> simp [coin]

private theorem coin_ac (p q : unitInterval) (h₀ : 0 < (q : ℝ)) (h₁ : (q : ℝ) < 1) :
    coin p ≪ coin q := by
  intro s hs
  have hEmpty : s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : (coin q) {x} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hs) bot_le
    have hPos : 0 < (coin q).real {x} := by
      rw [coin_singleton]
      cases x
      · exact sub_pos.mpr h₁
      · exact h₀
    exact hPos.ne' (by simp [measureReal_def, h])
  simp [hEmpty]

private theorem alt_ac_null : coin p₁ ≪ coin p₀ :=
  coin_ac p₁ p₀ (by norm_num [p₀]) (by norm_num [p₀])

private theorem null_ac_alt : coin p₀ ≪ coin p₁ :=
  coin_ac p₀ p₁ (by norm_num [p₁]) (by norm_num [p₁])

private theorem coin_distinct : coin p₀ ≠ coin p₁ := by
  intro h
  have hTrue := congrArg (fun μ : Measure Bool => μ.real {true}) h
  norm_num [coin_singleton, p₀, p₁] at hTrue

private noncomputable def lower : ℝ := Real.log (1 / 2)
private noncomputable def upper : ℝ := Real.log 2

private theorem lower_neg : lower < 0 :=
  Real.log_neg (by norm_num) (by norm_num)

private theorem upper_pos : 0 < upper :=
  Real.log_pos (by norm_num)

private theorem llr_coin (x : Bool) : llr (coin p₁) (coin p₀) x = if x then upper else lower := by
  have h := congrArg (fun μ : Measure Bool => μ {x})
    (Measure.withDensity_rnDeriv_eq (coin p₁) (coin p₀) alt_ac_null)
  change ((coin p₀).withDensity ((coin p₁).rnDeriv (coin p₀))) {x} = (coin p₁) {x} at h
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton] at h
  have hReal := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ← measureReal_def, coin_singleton] at hReal
  have hRatio : ((coin p₁).rnDeriv (coin p₀) x).toReal = if x then 2 else 1 / 2 := by
    cases x <;> norm_num [p₀, p₁] at hReal ⊢ <;> linarith
  rw [llr, hRatio]
  cases x <;> rfl

private theorem first_llr (ω : ℕ → Bool) :
    llrSum (coin p₀) (coin p₁) alt_ac_null null_ac_alt 1 ω =
      if ω 0 then upper else lower := by
  simpa [llrSum] using llr_coin (ω 0)

private theorem stops_first (ω : ℕ → Bool) :
    sprtTime (coin p₀) (coin p₁) alt_ac_null null_ac_alt lower upper ω = (1 : WithTop ℕ) := by
  apply le_antisymm
  · apply hittingAfter_le_of_mem (n := 1) (i := 1) le_rfl
    rw [first_llr]
    cases ω 0 <;> simp
  · exact le_hittingAfter ω

private theorem accepts_one :
    sprtAcceptOne (coin p₀) (coin p₁) alt_ac_null null_ac_alt lower upper =
      (fun ω : ℕ → Bool => ω 0) ⁻¹' {true} := by
  ext ω
  simp only [sprtAcceptOne, Set.mem_ofPred_eq, stops_first, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hAbove⟩
    have : n = 1 := WithTop.coe_injective hn.symm
    subst n
    rw [first_llr] at hAbove
    cases h : ω 0
    · exact ((lower_neg.trans upper_pos).not_ge (by simpa [h] using hAbove)).elim
    · rfl
  · intro h
    exact ⟨1, rfl, by simp [first_llr, h]⟩

private theorem accepts_zero :
    sprtAcceptZero (coin p₀) (coin p₁) alt_ac_null null_ac_alt lower upper =
      (fun ω : ℕ → Bool => ω 0) ⁻¹' {false} := by
  ext ω
  simp only [sprtAcceptZero, Set.mem_ofPred_eq, stops_first, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hBelow⟩
    have : n = 1 := WithTop.coe_injective hn.symm
    subst n
    rw [first_llr] at hBelow
    cases h : ω 0
    · rfl
    · exact ((lower_neg.trans upper_pos).not_ge (by simpa [h] using hBelow)).elim
  · intro h
    exact ⟨1, rfl, by simp [first_llr, h]⟩

private theorem product_first (p : unitInterval) (x : Bool) :
    (Measure.infinitePi (fun _ : ℕ => coin p)).real ((fun ω => ω 0) ⁻¹' {x}) =
      (coin p).real {x} := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0)
    (measurableSet_singleton x), Measure.infinitePi_map_eval]

-- Both error probabilities are one third and both boundaries are attained at the first step.
example :
    (1 / 3 : ℝ) ≤ Real.exp (-upper) * (1 - 1 / 3) ∧
    (1 / 3 : ℝ) ≤ Real.exp lower * (1 - 1 / 3) ∧
    Real.exp upper ≤ (1 - 1 / 3) / (1 / 3) ∧
    (1 / 3 : ℝ) / (1 - 1 / 3) ≤ Real.exp lower ∧
    (1 / 3 : ℝ) + 1 / 3 < 1 ∧
    (1 / 3 : ℝ) = Real.exp (-upper) * (1 - 1 / 3) ∧
    (1 / 3 : ℝ) = Real.exp lower * (1 - 1 / 3) ∧
    upper = Real.log ((1 - 1 / 3) / (1 / 3)) ∧
    lower = Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)) := by
  have hFinite (ω : ℕ → Bool) :
      sprtTime (coin p₀) (coin p₁) alt_ac_null null_ac_alt lower upper ω < ⊤ := by
    simp [stops_first]
  have hBoundary (ω : ℕ → Bool) (n : ℕ)
      (hn : sprtTime (coin p₀) (coin p₁) alt_ac_null null_ac_alt lower upper ω = n) :
      llrSum (coin p₀) (coin p₁) alt_ac_null null_ac_alt n ω = lower ∨
        llrSum (coin p₀) (coin p₁) alt_ac_null null_ac_alt n ω = upper := by
    rw [stops_first] at hn
    have : n = 1 := WithTop.coe_injective hn.symm
    subst n
    rw [first_llr]
    cases ω 0 <;> simp
  obtain ⟨hα, hβ, hUpper, hLower, hSum, hExact⟩ :=
    sprt_errorRate_threshold_bounds (coin p₀) (coin p₁) coin_distinct alt_ac_null null_ac_alt
      lower upper lower_neg upper_pos (Filter.Eventually.of_forall hFinite)
      (Filter.Eventually.of_forall hFinite) (1 / 3) (1 / 3)
      (by rw [accepts_one, product_first, coin_singleton]; rfl)
      (by rw [accepts_zero, product_first, coin_singleton]; norm_num [p₁])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hα, hβ, hUpper, hLower, hSum,
    hExact (Filter.Eventually.of_forall hBoundary) (Filter.Eventually.of_forall hBoundary)⟩
