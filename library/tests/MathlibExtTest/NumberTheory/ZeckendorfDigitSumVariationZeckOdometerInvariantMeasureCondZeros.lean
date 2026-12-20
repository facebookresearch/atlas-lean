/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros

open MeasureTheory MetaMathlibExt

namespace MathlibExtTest.NumberTheory

namespace ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]

-- Gap one after a zero at index `2`. Invariance alone rules out `μ {x₂ = 0} = 0`, since the
-- preimage of `{x₂ = 1}` under the odometer lies in `{x₂ = 0}`.
example (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    ENNReal.ofReal (1 / Real.goldenRatio) ≤
        ProbabilityTheory.cond μ {x | x 2 = false} {x | x 3 = false} ∧
      ProbabilityTheory.cond μ {x | x 2 = false} {x | x 3 = false} ≤
        ENNReal.ofReal (2 / Real.goldenRatio ^ 2) := by
  have hpos : μ {x | x 2 = false} ≠ 0 := by
    intro h0
    have hpre : zeckOdometer ⁻¹' {x | x 2 = true} ⊆ {x | x 2 = false} := by
      intro x hx
      rcases zeckOdometer_apply_eq_true_iff.mp hx with ⟨⟨-, h2, -⟩, -⟩ | ⟨-, i, hi, hi2, -⟩
      · exact h2
      · omega
    have h1 : μ {x | x 2 = true} = 0 := by
      rw [← hT.measure_preimage
        (measurableSet_eq_fun (measurable_pi_apply 2) measurable_const).nullMeasurableSet]
      exact measure_mono_null hpre h0
    have hu : {x : ℕ → Bool | x 2 = false} ∪ {x | x 2 = true} = Set.univ := by
      ext x
      cases x 2 <;> simp
    have := measure_union_null h0 h1
    rw [hu, measure_univ] at this
    exact one_ne_zero this
  have h := zeckOdometer_invariant_measure_cond_zeros μ hX hT (ℓ := 1) (k := fun i => i + 2)
    le_rfl (fun i hi => by omega) (A := {x | x 2 = false})
    (fun x y h hx => (h 2 le_rfl le_rfl).symm.trans hx) (fun x hx => hx) hpos
  have hE : {x : ℕ → Bool | ∀ i, 1 ≤ i → i ≤ 1 → x (i + 2) = false} = {x | x 3 = false} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h 1 le_rfl le_rfl
    · intro h i hi hi'
      obtain rfl : i = 1 := by omega
      exact h
  simpa only [hE, pow_one] using h

-- Two prescribed zeros at gaps one and two after the event `{x₂ = 1, x₄ = 0}`, which depends
-- on the digits of indices `2, 3, 4` and ends in a zero at index `4`.
example (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (hA : μ {x | x 2 = true ∧ x 4 = false} ≠ 0) :
    ENNReal.ofReal (1 / Real.goldenRatio ^ 2) ≤
        ProbabilityTheory.cond μ {x | x 2 = true ∧ x 4 = false}
          {x | x 5 = false ∧ x 7 = false} ∧
      ProbabilityTheory.cond μ {x | x 2 = true ∧ x 4 = false}
          {x | x 5 = false ∧ x 7 = false} ≤
        ENNReal.ofReal ((2 / Real.goldenRatio ^ 2) ^ 2) := by
  have h := zeckOdometer_invariant_measure_cond_zeros μ hX hT (ℓ := 2)
    (k := fun i => if i = 0 then 4 else 2 * i + 3) (by simp)
    (fun i hi => by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide)
    (A := {x | x 2 = true ∧ x 4 = false})
    (fun x y h hx => ⟨(h 2 le_rfl (by simp)).symm.trans hx.1,
      (h 4 (by omega) (by simp)).symm.trans hx.2⟩)
    (fun x hx => hx.2) hA
  have hE : {x : ℕ → Bool | ∀ i, 1 ≤ i → i ≤ 2 →
      x (if i = 0 then 4 else 2 * i + 3) = false} = {x | x 5 = false ∧ x 7 = false} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨h 1 le_rfl (by omega), h 2 (by omega) le_rfl⟩
    · rintro ⟨h5, h7⟩ i hi hi'
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · exact h5
      · exact h7
  simpa only [hE] using h

-- A corollary of both bounds: for `ℓ ≥ 1` the prescribed zeros are neither almost impossible
-- nor almost sure given `A`, since `0 < 1/φ^ℓ` and `(2/φ²)^ℓ < 1`.
example (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ → ℕ} (hk0 : 2 ≤ k 0) (hk : ∀ i < ℓ, k i < k (i + 1))
    {A : Set (ℕ → Bool)} (hA : ∀ x y, (∀ i, 2 ≤ i → i ≤ k 0 → x i = y i) → x ∈ A → y ∈ A)
    (hA0 : ∀ x ∈ A, x (k 0) = false) (hApos : μ A ≠ 0) :
    0 < ProbabilityTheory.cond μ A {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false} ∧
      ProbabilityTheory.cond μ A {x | ∀ i, 1 ≤ i → i ≤ ℓ → x (k i) = false} < 1 := by
  obtain ⟨hlo, hhi⟩ := zeckOdometer_invariant_measure_cond_zeros μ hX hT hk0 hk hA hA0 hApos
  have hφ := Real.goldenRatio_pos
  have hr : 2 / Real.goldenRatio ^ 2 < 1 := by
    rw [div_lt_one (by positivity), Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have hr0 : 0 ≤ 2 / Real.goldenRatio ^ 2 := by positivity
  refine ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlo, hhi.trans_lt ?_⟩
  rw [ENNReal.ofReal_lt_one]
  exact pow_lt_one₀ hr0 hr (by omega)

end ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros

end MathlibExtTest.NumberTheory
