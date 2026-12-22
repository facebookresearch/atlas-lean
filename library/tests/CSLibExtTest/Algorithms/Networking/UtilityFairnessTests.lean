/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Networking.UtilityFairness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for utility-fair rate allocations -/

namespace Cslib.Algorithms.Networking

/-! ## One link of capacity 2 shared by two sources -/

private def sharedLink : RateNetwork 1 2 where
  capacity := fun _ => 2
  routing := fun _ _ => 1
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ _ => by norm_num

private theorem mem_sharedLink (x : Fin 2 → ℝ) :
    x ∈ sharedLink.feasible ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2 := by
  simp [RateNetwork.mem_feasible_iff, sharedLink, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

-- The logarithm, with the value `⊥` at the rates that are not positive.
private noncomputable def logUtility (r : ℝ) : EReal := if 0 < r then (Real.log r : EReal) else ⊥

-- A finite sum in `EReal` with a term `⊥` is `⊥`.
private theorem sum_eq_bot_of_eq_bot {ι : Type*} [Fintype ι] (f : ι → EReal) (i : ι)
    (hi : f i = ⊥) : ∑ j, f j = ⊥ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, EReal.bot_add]

-- With the identity as every utility and no costs, utility fairness maximizes the throughput, and
-- giving the whole link to one source is utility-fair: zero rates are allowed.
example : sharedLink.IsUtilityFair (fun _ r => (r : EReal)) (fun _ _ => 0) ![2, 0] := by
  refine ⟨by norm_num [mem_sharedLink], fun y hy => ?_⟩
  obtain ⟨-, -, hsum⟩ := (mem_sharedLink y).1 hy
  simp only [Finset.sum_const_zero, sub_zero]
  rw [← EReal.coe_finsetSum, ← EReal.coe_finsetSum, EReal.coe_le_coe_iff]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

-- With the logarithm as every utility and no costs, the allocation with a zero rate is not
-- utility-fair: its objective is `⊥`, below that of the equal split.
example : ¬ sharedLink.IsUtilityFair (fun _ => logUtility) (fun _ _ => 0) ![2, 0] := by
  rintro ⟨-, h⟩
  have := h ![1, 1] (by norm_num [mem_sharedLink])
  simp [logUtility, Fin.sum_univ_two] at this

-- With the logarithm as every utility and no costs, the equal split is utility-fair.
example : sharedLink.IsUtilityFair (fun _ => logUtility) (fun _ _ => 0) ![1, 1] := by
  refine ⟨by norm_num [mem_sharedLink], fun y hy => ?_⟩
  obtain ⟨h0, h1, hsum⟩ := (mem_sharedLink y).1 hy
  have hright : ∑ s : Fin 2, logUtility (![1, 1] s) = 0 := by
    simp [logUtility, Fin.sum_univ_two]
  simp only [Finset.sum_const_zero, sub_zero, hright]
  by_cases hy0 : 0 < y 0
  · by_cases hy1 : 0 < y 1
    · have hlog : Real.log (y 0) + Real.log (y 1) ≤ 0 := by
        rw [← Real.log_mul hy0.ne' hy1.ne']
        exact Real.log_nonpos (by positivity) (by
          nlinarith [sq_nonneg (y 0 - y 1), mul_nonneg (add_nonneg h0 h1) (sub_nonneg.2 hsum)])
      simp only [Fin.sum_univ_two, logUtility, hy0, hy1, ↓reduceIte]
      exact_mod_cast hlog
    · have : logUtility (y 1) = ⊥ := by simp [logUtility, hy1]
      rw [sum_eq_bot_of_eq_bot _ 1 this]
      exact bot_le
  · have : logUtility (y 0) = ⊥ := by simp [logUtility, hy0]
    rw [sum_eq_bot_of_eq_bot _ 0 this]
    exact bot_le

/-! ## Zero rates and the logarithm

In any network, with the logarithm as every utility and no costs, every rate of a utility-fair
allocation is positive: a common positive rate is feasible and has a finite objective, while an
allocation with a zero rate has the objective `⊥`. -/

example {L S : ℕ} (N : RateNetwork L S) (x : Fin S → ℝ)
    (hx : N.IsUtilityFair (fun _ => logUtility) (fun _ _ => 0) x) (s : Fin S) : 0 < x s := by
  by_contra hs
  obtain ⟨r, hr, hrf⟩ := N.exists_pos_const_mem_feasible
  have h := hx.2 _ hrf
  have hbot : ∑ i, logUtility (x i) = ⊥ := sum_eq_bot_of_eq_bot _ s (by simp [logUtility, hs])
  have hfin : ∑ _i : Fin S, logUtility r = ((∑ _i : Fin S, Real.log r : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    simp [logUtility, hr]
  simp only [Finset.sum_const_zero, sub_zero, hbot, le_bot_iff, hfin] at h
  exact EReal.coe_ne_bot _ h

end Cslib.Algorithms.Networking
