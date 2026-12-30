/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.TwoPhaseSquare

/-!
# Tests for the two-phase square counterexample
-/

namespace MathlibExtTest.Analysis.TwoPhaseSquare

open MeasureTheory
open scoped ContDiff
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)

example (x : E) : twoPhase 1 2 (∅ : Set E) x = 2 := by simp [twoPhase]

example : firstEigenvalue (∅ : Set E) (twoPhase 1 2 ∅) = 0 := by
  have he : {u : E → ℝ | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ ∅ ∧ u ≠ 0} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    rintro ⟨-, -, ht, hn⟩
    exact hn (funext fun x => image_eq_zero_of_notMem_tsupport fun hx => ht hx)
  rw [firstEigenvalue, he, Set.image_empty, Real.sInf_empty]

example : 0 < volume.real high ∧ volume.real high < volume.real square ∧
    IsConnected square ∧ IsOpen square ∧ Bornology.IsBounded square :=
  ⟨high_area.1, high_area.2, square_connected, square_open, square_bounded⟩

example {A : Set E} (hA : MeasurableSet A) (g : Lp E 2 (volume : Measure E)) :
    flux 1 hA g = g := by simp [flux]

example (p : E →L[ℝ] ℝ) : ∃ A ⊆ cell, MeasurableSet A ∧ volume.real A = 1 / 2 ∧
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ cell ∧
      (∀ x, ‖v x‖ ≤ 1) ∧ (∫ x in cell, twoPhase (1 / 2) 1 A x * ‖p + fderiv ℝ v x‖ ^ 2) <
        2 / 3 * ‖p‖ ^ 2 + 1 / 10 := by
  have h := exists_layers p 0 (l := 1) (a := 1 / 2) (s := 1 / 2) (ε := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [twoPhase, Set.ofPred_mem_eq] at h ⊢
  exact h

example : ∃ d : ℕ, 1 ≤ d ∧ ∃ Ω : Set (EuclideanSpace ℝ (Fin d)), IsOpen Ω ∧
    IsConnected Ω ∧ Bornology.IsBounded Ω ∧ ∃ κ α β : ℝ, 0 < κ ∧ κ < (volume Ω).toReal ∧
    0 < α ∧ α < β ∧ ∀ A ⊆ Ω, MeasurableSet A → (volume A).toReal ≤ κ →
      ∃ B ⊆ Ω, MeasurableSet B ∧ (volume B).toReal ≤ κ ∧
        firstEigenvalue Ω (twoPhase α β B) < firstEigenvalue Ω (twoPhase α β A) := by
  have h := twoPhaseOptimalDesignExists_refuted
  unfold twoPhaseOptimalDesignExists at h
  push Not at h
  exact h

end MathlibExtTest.Analysis.TwoPhaseSquare
