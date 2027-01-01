/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
import MathlibExt.NumberTheory.ZeckendorfRenewal

/-!
# Tests for unique ergodicity of the Zeckendorf odometer

The unique invariant probability measure assigns positive probability to both possible
values of the first Zeckendorf digit.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 15 (`jis-2024-24.3.2-prop-15`), first part.
-/

namespace MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic

open MeasureTheory MetaMathlibExt

private theorem invariant_measure_charges_both_digits :
    ∃! μ : Measure (ℕ → Bool),
      IsProbabilityMeasure μ ∧ μ zeckAdicᶜ = 0 ∧
        MeasurePreserving zeckOdometer μ μ ∧
        μ {x | x 2 = false} ≠ 0 ∧ μ {x | x 2 = true} ≠ 0 := by
  obtain ⟨μ, ⟨hprob, hX, hT⟩, huniq⟩ := zeckOdometer_uniquely_ergodic
  let := hprob
  have hpos (b : Bool) : μ {x | x 2 = b} ≠ 0 := by
    let y := if b then zeckAdicOfNat 1 else zeckAdicOfNat 0
    have hy : y ∈ zeckAdic := by
      cases b <;> exact zeckAdicOfNat_mem_zeckAdic _
    have hy2 : y 2 = b := by
      cases b
      · simp only [y, Bool.false_eq_true, ite_false, zeckAdicOfNat, Nat.zeckendorf_zero,
          List.not_mem_nil, decide_false]
      · have h := zeckAdicOfNat_sum_fib (l := [2])
          (by unfold List.IsZeckendorfRep; decide) 2
        change zeckAdicOfNat 1 2 = true
        simpa using h
    have h := (zeckOdometer_invariant_measure_renewal μ hX hT
      (k := 2) (ℓ₀ := 1) le_rfl hy hy).1
    have hA : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 1 → x (i + 2) = y i} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x i hi hi'
      omega
    have hC : {x : ℕ → Bool | ∀ i, 2 ≤ i → i ≤ 1 → x i = y i} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x i hi hi'
      omega
    rw [hA, hC] at h
    have hμuniv : μ Set.univ = 1 := measure_univ
    rw [hμuniv] at h
    intro hzero
    have hE : μ {x | x (2 + 1) = false ∧ ∀ i, 2 ≤ i → i ≤ 2 → x i = y i} = 0 := by
      apply measure_mono_null (t := {x | x 2 = b}) _ hzero
      intro x hx
      exact (hx.2 2 le_rfl le_rfl).trans hy2
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hE] at h
    simp at h
  refine ⟨μ, ⟨hprob, hX, hT, hpos false, hpos true⟩, ?_⟩
  rintro ν ⟨hνprob, hνX, hνT, _, _⟩
  exact huniq ν ⟨hνprob, hνX, hνT⟩

-- Every iterate of the odometer, such as adding three, is continuous.
example : Continuous zeckOdometer^[3] := continuous_zeckOdometer.iterate 3

-- The Zeckendorf-adic integers form a compact subset of the Cantor space.
example : IsCompact zeckAdic := isClosed_zeckAdic.isCompact

end MathlibExtTest.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
