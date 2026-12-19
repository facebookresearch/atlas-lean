/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.PositivityOfScalarMeasures

open Set MeasureTheory
open scoped ComplexOrder ENNReal

-- The three-point example disproves closure of nonnegative-mass sets under union.
example : ¬∀ (ν : SignedMeasure (Fin 3)) (A B : Set (Fin 3)),
    MeasurableSet A → MeasurableSet B → 0 ≤ ν A → 0 ≤ ν B → 0 ≤ ν (A ∪ B) := by
  obtain ⟨ν, A, B, hA, hB, ha, hb, hu⟩ := exists_zero_signed_masses_negative_union
  exact fun h ↦ hu.not_ge (h ν A B hA hB ha.ge hb.ge)

-- In particular the negative-union example has overlapping sets: disjoint ones do add.
example : ∃ (ν : SignedMeasure (Fin 3)) (A B : Set (Fin 3)), ¬Disjoint A B ∧ ν (A ∪ B) < 0 := by
  obtain ⟨ν, A, B, hA, hB, ha, hb, hu⟩ := exists_zero_signed_masses_negative_union
  refine ⟨ν, A, B, fun hd ↦ ?_, hu⟩
  simp [ν.of_union hd hA hB, ha, hb] at hu

private noncomputable def signs : SignedMeasure Bool :=
  VectorMeasure.dirac false (1 : ℝ) + VectorMeasure.dirac true (-1 : ℝ)

-- Absolute values of a positive and a negative atom cannot be one additive measure.
example : ¬∃ μ : Measure Bool, ∀ E, MeasurableSet E → μ E = ‖signs E‖ₑ := by
  intro h
  rcases (exists_measure_abs_apply_iff signs).mp h with h | h
  · have := h {true} (.singleton true)
    norm_num [signs, add_apply] at this
  · have := h {false} (.singleton false)
    norm_num [signs, add_apply] at this

-- Constant sign includes the negative point mass.
example : ∃ μ : Measure Bool, ∀ E, MeasurableSet E → μ E =
    ‖(VectorMeasure.dirac true (-1 : ℝ)) E‖ₑ := by
  apply (exists_measure_abs_apply_iff _).mpr
  right; intro E _
  by_cases h : true ∈ E <;> simp [h]

-- A purely imaginary point mass is not positive even though its norm is one.
example : let v : ComplexMeasure Unit := VectorMeasure.dirac () Complex.I
    v univ ≠ (v.variation.real univ : ℂ) := by
  dsimp only
  intro h
  have h' := (complex_mass_eq_variation_iff_nonneg _).mp h univ .univ
  simp [Complex.nonneg_iff] at h'

-- The zero complex measure is a boundary case for the converse implication.
example : (0 : ComplexMeasure Bool) univ = ((0 : ComplexMeasure Bool).variation.real univ : ℂ) :=
  (complex_mass_eq_variation_iff_nonneg 0).mpr (by simp)
