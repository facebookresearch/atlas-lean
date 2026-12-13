/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.ProductTorusMaps
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

noncomputable section

open TorusPhase Set

namespace ProductTorusMapsTest

-- Each row of the identity has finite support, but the supports have infinite union.
example : ¬ ∃ S : Finset ℕ, ∀ j, (rows (ContinuousMap.id (UnitAddTorus ℕ)) j).support ⊆ S := by
  rintro ⟨S, h⟩
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset S
  apply hi; apply h i; rw [rows_id, Finsupp.mem_support_iff, Finsupp.single_eq_same]; decide

private def inner (j : ℕ) : ℕ →₀ ℤ := Finsupp.single (2 * j) (-2)
private def outer (j : ℕ) : ℕ →₀ ℤ := Finsupp.single (j + 1) 3

-- Order of composition: read row j+1 of the inner matrix and multiply it by three.
example (j : ℕ) :
    rows ((model outer).comp (model inner)) j = Finsupp.single (2 * (j + 1)) (-6) := by
  rw [rows_comp, rows_model, rows_model, rowProduct, outer]
  rw [Finsupp.sum_single_index (h := fun j v ↦ v • inner j) (zero_smul ℤ _)]
  ext i; by_cases hi : i = 2 * (j + 1) <;> simp [inner, hi]

-- Reversing composition changes the zeroth row: it now reads input 1, rather than input 2.
example : rows ((model inner).comp (model outer)) 0 = Finsupp.single 1 (-6) := by
  rw [rows_comp, rows_model, rows_model, rowProduct, inner]
  rw [Finsupp.sum_single_index (h := fun j v ↦ v • outer j) (zero_smul ℤ _)]
  ext i; by_cases hi : i = 1 <;> simp [outer, hi]

-- This real phase observes *every* input coordinate but has zero winding on every axis.
private def term (n : ℕ) (x : UnitAddTorus ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * min 1 (dist (x n) 0)
private def signal : C(UnitAddTorus ℕ, ℝ) where
  toFun x := ∑' n, term n x
  continuous_toFun := by
    apply continuous_tsum (u := fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1))
    · intro n; unfold term; fun_prop
    · simpa only [pow_succ] using
        (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_right (1 / 2)
    · intro n x; rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term; positivity)]
      exact mul_le_of_le_one_right (by positivity) (min_le_left ..)
private lemma signal_zero : signal 0 = 0 := by simp [signal, term]
private def wrapped : C(UnitAddTorus ℕ, UnitAddCircle) :=
  ⟨fun x ↦ ↑(signal x), (AddCircle.continuous_mk' _).comp signal.continuous⟩
private theorem wrapped_form : Represents wrapped 0 signal := by
  apply (represents_iff ..).mpr; refine ⟨signal_zero, fun x ↦ ?_⟩
  change _ = (↑(signal 0) : UnitAddCircle) + character 0 x + _
  rw [signal_zero, character_apply]; simp; rfl

example : coeff wrapped = 0 ∧ phase wrapped = signal := by
  have h := TorusPhase.unique wrapped_form; exact ⟨h.1.symm, h.2.symm⟩

example : wrapped.Homotopic 0 := by
  apply (ker_iff_null wrapped).mp; change coeffHom wrapped = 0
  rw [coeffHom_apply]; exact (TorusPhase.unique wrapped_form).1.symm

-- Adding a genuine winding leaves the infinite-coordinate phase in place.
example (n : ℕ) :
    coeff (wrapped + character (Finsupp.single n (-3))) = Finsupp.single n (-3) := by
  rw [(add_coordinates ..).1, coeff_character, (TorusPhase.unique wrapped_form).1.symm, zero_add]

private def half : UnitAddCircle := ↑(1 / 2 : ℝ)
private lemma half_ne : half ≠ 0 := fun e ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by constructor <;> norm_num)).mp e)
private lemma pulse (j : ℕ) : signal (Pi.single j half) =
    (1 / 2 : ℝ) ^ (j + 1) * min 1 (dist half 0) := by
  change ∑' n, term n (Pi.single j half) = _
  rw [tsum_eq_single j]; · simp [term]
  intro b hb; simp [term, Pi.single_eq_of_ne hb]

example : ¬ ∃ S : Finset ℕ, ∀ x y : UnitAddTorus ℕ,
    (∀ i ∈ S, x i = y i) → wrapped x = wrapped y := by
  rintro ⟨S, h⟩; obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset S
  have H := h (Pi.single j half) 0 fun i hi ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj) _
  change (↑(signal (Pi.single j half)) : UnitAddCircle) = ↑(signal 0) at H
  rw [signal_zero, AddCircle.coe_zero, pulse] at H
  have pos : 0 < dist half 0 := dist_pos.mpr half_ne
  have p : 0 < (1 / 2 : ℝ) ^ (j + 1) * min 1 (dist half 0) := by positivity
  have q : (1 / 2 : ℝ) ^ (j + 1) * min 1 (dist half 0) < 1 :=
    (mul_le_of_le_one_right (by positivity) (min_le_left ..)).trans_lt
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  exact p.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨p.le, q⟩).mp H)

end ProductTorusMapsTest
