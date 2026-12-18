/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasurePhiMixing

/-!
# Tests for mixing of the Zeckendorf digits
-/

open MeasureTheory MetaMathlibExt

private lemma digit_bound (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (k : ℕ) (hk : 1 ≤ k) (b : Bool) :
    |(ProbabilityTheory.cond μ {x | x 2 = false} {x | x (k + 2) = b}).toReal -
      (μ {x | x (k + 2) = b}).toReal| ≤ 2 / Real.goldenRatio ^ (2 * k) := by
  have hA : MeasurableSet[⨆ j ∈ Finset.Icc 1 1,
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance]
      {x | x 2 = false} := by
    have h : MeasurableSet[MeasurableSpace.comap (fun x : ℕ → Bool => x 2) inferInstance]
        {x | x 2 = false} :=
      MeasurableSpace.measurableSet_comap.mpr ⟨{false}, MeasurableSet.singleton _, rfl⟩
    have hle : MeasurableSpace.comap (fun x : ℕ → Bool => x 2) inferInstance ≤
        ⨆ j ∈ Finset.Icc 1 1,
          MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance :=
      le_iSup_of_le 1 (le_iSup_of_le (by simp : 1 ∈ Finset.Icc 1 1) le_rfl)
    exact hle _ h
  have hB : MeasurableSet[⨆ (j : ℕ) (_ : k + 1 ≤ j),
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance]
      {x | x (k + 2) = b} := by
    have h : MeasurableSet[MeasurableSpace.comap (fun x : ℕ → Bool => x (k + 2)) inferInstance]
        {x | x (k + 2) = b} :=
      MeasurableSpace.measurableSet_comap.mpr ⟨{b}, MeasurableSet.singleton _, rfl⟩
    have hle : MeasurableSpace.comap (fun x : ℕ → Bool => x (k + 2)) inferInstance ≤
        ⨆ (j : ℕ) (_ : k + 1 ≤ j),
          MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance :=
      le_iSup_of_le (k + 1) (le_iSup_of_le (le_refl (k + 1)) le_rfl)
    exact hle _ h
  have hpos : μ {x | x 2 = false} ≠ 0 := by
    have hy : (fun _ => false : ℕ → Bool) ∈ zeckAdic := ⟨rfl, rfl, fun _ => Or.inl rfl⟩
    have h := zeckOdometer_invariant_measure_cylinder μ hX hT (by decide : 2 ≤ 2) hy
    have he : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 2 → x i = false} =
        {x | x 2 = false} := by
      ext x
      constructor
      · exact fun hx => hx 2 le_rfl le_rfl
      · intro hx i hi hi'
        obtain rfl : i = 2 := by omega
        exact hx
    simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.reduceSub, pow_one] at h
    rw [h]
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr Real.goldenRatio_pos)).ne'
  exact zeckOdometer_invariant_measure_phi_mixing μ hX hT hk (by decide) hA hB hpos

-- Both values of a later digit are tested at a lag where the bound is strictly below one.
example : ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ μ zeckAdicᶜ = 0 ∧
    MeasurePreserving zeckOdometer μ μ ∧ ∀ b : Bool,
      |(ProbabilityTheory.cond μ {x | x 2 = false} {x | x 6 = b}).toReal -
        (μ {x | x 6 = b}).toReal| ≤ 2 / Real.goldenRatio ^ 8 := by
  obtain ⟨μ, ⟨hprob, hX, hT⟩, _⟩ := zeckOdometer_uniquely_ergodic
  let := hprob
  exact ⟨μ, hprob, hX, hT, fun b => digit_bound μ hX hT 4 (by decide) b⟩

-- The theorem also supplies the full hypothesis of Bradley's coefficient inequality.
example (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {A B : Set (ℕ → Bool)}
    (hA : MeasurableSet[⨆ j ∈ Finset.Icc 1 p,
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance] A)
    (hB : MeasurableSet[⨆ (j : ℕ) (_ : k + p ≤ j),
      MeasurableSpace.comap (fun x : ℕ → Bool => x (j + 1)) inferInstance] B) :
    |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| ≤
      (2 / Real.goldenRatio ^ (2 * k)) / 2 := by
  exact alpha_mixing_le_half_phi_mixing μ (fun j x => x (j + 1))
    (fun j => measurable_pi_apply _) _
    (fun p hp A B hA hB hA0 => zeckOdometer_invariant_measure_phi_mixing μ hX hT hk hp hA hB hA0)
    hp hA hB
