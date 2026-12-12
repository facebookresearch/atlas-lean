/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Decision.CostlySecondLook

/-! # Tests for the least expected loss with an optional perfect second look -/

open Finset MathlibExt.Probability.Decision.CostlySecondLook

/-! The page's exercise: two signs of masses `7/20` and `13/20`, stopping risks `4/7` and `2/13`,
no loss once the state is known, and the price `d = 1/4`. Two states, two actions, the loss
`8/7` for a wrong action and `0` for the right one; the first sign leaves the two states equally
likely, the second gives them the posterior `(7/52, 45/52)`. -/

private noncomputable def w : Fin 2 → Fin 2 → ℝ := ![![7/40, 7/80], ![7/40, 45/80]]

private noncomputable def L : Fin 2 → Fin 2 → ℝ := fun s a => if s = a then 0 else 8/7

private theorem w_nonneg (s y : Fin 2) : 0 ≤ w s y := by
  fin_cases s <;> fin_cases y <;> norm_num [w]

private theorem mass_zero : ∑ s, w s 0 = 7/20 := by
  norm_num [w, Fin.sum_univ_two]

private theorem mass_one : ∑ s, w s 1 = 13/20 := by
  norm_num [w, Fin.sum_univ_two]

-- The stopping risk after the first sign is `4/7` for either action.
private theorem stop_zero :
    univ.inf' univ_nonempty (fun a => ∑ s, w s 0 / (∑ s, w s 0) * L s a) = 4/7 := by
  rw [mass_zero]
  apply le_antisymm
  · exact (inf'_le _ (mem_univ 0)).trans_eq (by norm_num [w, L, Fin.sum_univ_two])
  · exact le_inf' _ _ fun a _ => by fin_cases a <;> norm_num [w, L, Fin.sum_univ_two]

-- After the second sign, action `1` has risk `2/13` and action `0` has risk `90/91`.
private theorem stop_one :
    univ.inf' univ_nonempty (fun a => ∑ s, w s 1 / (∑ s, w s 1) * L s a) = 2/13 := by
  rw [mass_one]
  apply le_antisymm
  · exact (inf'_le _ (mem_univ 1)).trans_eq (by norm_num [w, L, Fin.sum_univ_two])
  · exact le_inf' _ _ fun a _ => by fin_cases a <;> norm_num [w, L, Fin.sum_univ_two]

-- Once the state is known the right action costs nothing.
private theorem informed_zero (y : Fin 2) :
    ∑ s, w s y / (∑ s, w s y) * univ.inf' univ_nonempty (L s) = 0 := by
  have h (s : Fin 2) : univ.inf' univ_nonempty (L s) = 0 :=
    le_antisymm ((inf'_le _ (mem_univ s)).trans_eq (by simp [L]))
      (le_inf' _ _ fun a _ => by unfold L; split_ifs <;> norm_num)
  simp [h]

-- The least loss at price `d`, when both signs have positive mass.
private theorem least_value (d : ℝ) :
    ∑ y ∈ univ.filter (fun y => 0 < ∑ s, w s y), (∑ s, w s y) *
        min (univ.inf' univ_nonempty fun a => ∑ s, w s y / (∑ s, w s y) * L s a)
          (d + ∑ s, w s y / (∑ s, w s y) * univ.inf' univ_nonempty (L s)) =
      7/20 * min (4/7) d + 13/20 * min (2/13) d := by
  have hpos : univ.filter (fun y : Fin 2 => 0 < ∑ s, w s y) = univ :=
    filter_true_of_mem fun y _ => by fin_cases y <;> norm_num [w, Fin.sum_univ_two]
  rw [hpos, Fin.sum_univ_two, stop_zero, stop_one, informed_zero, informed_zero, mass_zero,
    mass_one, add_zero]

-- Buying only after the first sign is optimal: the least expected loss is
-- `(7/20)(1/4) + (13/20)(2/13) = 3/16`.
example : IsLeast (Set.range fun π : Fin 2 → Fin 2 ⊕ (Fin 2 → Fin 2) =>
    ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => 1/4 + L s (f s)) (π y)) (3/16) := by
  have h := (costly_second_look w w_nonneg L (1/4)).2
  rw [least_value] at h
  convert h using 1
  rw [min_eq_right (by norm_num), min_eq_left (by norm_num)]
  norm_num

-- If the purchase must be decided before the sign, the better of the two fixed choices costs
-- `min {1/4, 3/10} = 1/4`, more than `3/16`.
example (π : Fin 2 → Fin 2 ⊕ (Fin 2 → Fin 2))
    (hπ : (∀ y, ∃ a, π y = Sum.inl a) ∨ ∀ y, ∃ f, π y = Sum.inr f) :
    1/4 ≤ ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => 1/4 + L s (f s)) (π y) := by
  rcases hπ with hstop | hbuy
  · -- Stopping at both signs costs the same at every price; at price `1` the least loss is `3/10`.
    have h := (costly_second_look w w_nonneg L 1).2.2 ⟨π, rfl⟩
    rw [least_value, min_eq_left (by norm_num), min_eq_left (by norm_num)] at h
    have hsame : ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => 1 + L s (f s)) (π y) =
        ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => 1/4 + L s (f s)) (π y) :=
      sum_congr rfl fun y _ => by obtain ⟨a, ha⟩ := hstop y; simp [ha]
    rw [← hsame]
    beta_reduce at h
    linarith
  · -- Buying at both signs pays the price on the whole mass `1`, and the losses are nonnegative.
    have hL (s a : Fin 2) : 0 ≤ L s a := by unfold L; split_ifs <;> norm_num
    calc (1 : ℝ) / 4 = ∑ y, ∑ s, w s y * (1/4) := by
          norm_num [Fin.sum_univ_two, w]
      _ ≤ ∑ y, ∑ s, w s y * Sum.elim (fun a => L s a) (fun f => 1/4 + L s (f s)) (π y) := by
          refine sum_le_sum fun y _ => sum_le_sum fun s _ => ?_
          obtain ⟨f, hf⟩ := hbuy y
          rw [hf, Sum.elim_inr]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hL s (f s))) (w_nonneg s y)
