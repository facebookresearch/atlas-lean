/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.BilinearBoxes
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long factors in Vaughan's identity

Split at the square root of the scale, interchanging the factors on
the upper part. Only the shorter factor needs a dyadic subdivision.
-/

public section

open Finset

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma log_count {P : ℕ} {L : ℝ} (hl : 1 + Real.log (2 * P) ≤ L) :
    (↑(Nat.log 2 (2 * P) + 1) : ℝ) ≤ 2 * L := by
  have h := Real.natLog_le_logb (2 * P) 2
  unfold Real.logb at h
  push_cast at *
  have ht : 1 / 2 ≤ Real.log 2 := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hu
    linarith
  have he := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp h
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * P)))]

private lemma dyadic {P M U : ℕ} {Q L : ℝ} {z : ℕ → ℂ} (hz : FactorCancellation P M Q z)
    (hn : ∀ n, ‖z n‖ ≤ 1) (hl : 0 ≤ L) (hq : 0 < Q) (hU : 2 * Q ^ 2 ≤ U)
    (hc : (↑(Nat.log 2 (2 * P) + 1) : ℝ) ≤ 2 * L)
    {A B : ℕ → ℝ} (ha : ∀ i ∈ Icc 1 (2 * P), |A i| ≤ L)
    (hb : ∀ y ∈ Icc 1 (2 * P), |B y| ≤ L) (hs : ∀ i ≤ U, A i = 0)
    (ht : ∀ i j : ℕ, M < i → i * j ≤ 2 * P → A i = 0 ∨ B j = 0) :
    ‖boxSum P (Icc 1 (2 * P)) A B z‖ ≤ 8 * L ^ 3 * P / Q := by
  let T := (Icc 1 (2 * P)).filter (fun i => U < i ∧ i ≤ M)
  have he : boxSum P T A B z = boxSum P (Icc 1 (2 * P)) A B z := by
    refine sum_subset (filter_subset _ _) fun i hi hit => sum_eq_zero fun j hj => ?_
    by_cases hu : i ≤ U
    · simp [hs i hu]
    have hm : M < i := lt_of_not_ge fun h => hit (mem_filter.mpr ⟨hi, lt_of_not_ge hu, h⟩)
    by_cases h : i * j ≤ 2 * P
    · rcases ht i j hm h with h' | h' <;> simp [h']
    · simp [window, h]
  let N := Nat.log 2 (2 * P) + 1
  have hmem (i) (hi : i ∈ T) : Nat.log 2 i ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hi).1).2))
  rw [← he, boxSum, ← sum_fiberwise_of_maps_to hmem]
  have hw (k : ℕ) (_ : k ∈ range N) :
      ‖boxSum P (T.filter (fun i => Nat.log 2 i = k)) A B z‖ ≤ 4 * L ^ 2 * P / Q := by
    let S := T.filter (fun i => Nat.log 2 i = k)
    have hs' : S ⊆ Ico (2 ^ k) (2 * 2 ^ k) := by
      intro i hi
      obtain ⟨hi, hik⟩ := mem_filter.mp hi
      have hi' : 0 < i := (mem_Icc.mp (mem_filter.mp hi).1).1
      rw [← hik, mem_Ico, ← pow_succ']
      exact ⟨Nat.pow_log_le_self 2 hi'.ne', Nat.lt_pow_succ_log_self (by decide) i⟩
    rcases S.eq_empty_or_nonempty with hh | ⟨i, hi⟩
    · change ‖boxSum P S A B z‖ ≤ _
      rw [hh, boxSum, sum_empty, norm_zero]
      positivity
    have hu := (mem_filter.mp (mem_filter.mp hi).1).2.1
    have hx : (U : ℝ) < 2 * (↑(2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hu.trans (mem_Ico.mp (hs' hi)).2
    refine box_bound hz hn hl hq (by positivity) (by linarith) hs' ?_ ?_ hb
    · intro j hj
      obtain ⟨hj, _, hj'⟩ := mem_filter.mp (mem_filter.mp hj).1
      exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hj'⟩
    · exact fun j hj => ha j (mem_filter.mp (mem_filter.mp hj).1).1
  refine (norm_sum_le_of_le _ hw).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

private lemma swap_box (P : ℕ) (A B : ℕ → ℝ) (z : ℕ → ℂ) :
    boxSum P (Icc 1 (2 * P)) A B z = boxSum P (Icc 1 (2 * P)) B A z := by
  unfold boxSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm j i, mul_comm (A j : ℂ)]

/-- Suppose `P = M²`, `L ≥ 0`, `L ≥ 1 + log(2P)`, `Q > 0`, and `2Q² ≤ U`.
For a sequence bounded by one satisfying `FactorCancellation P (2M) Q`,
and two coefficients bounded in absolute value by `L` on `[1,2P]` and
vanishing at and below `U`, the sum is bounded by `16L³P/Q`. -/
theorem typeII_bound {P M U : ℕ} {Q L : ℝ} {z : ℕ → ℂ} (hp : P = M ^ 2)
    (hz : FactorCancellation P (2 * M) Q z) (hn : ∀ n, ‖z n‖ ≤ 1)
    (hl : 0 ≤ L) (hl' : 1 + Real.log (2 * P) ≤ L) (hq : 0 < Q) (hU : 2 * Q ^ 2 ≤ U)
    {A B : ℕ → ℝ} (ha : ∀ i ∈ Icc 1 (2 * P), |A i| ≤ L)
    (hb : ∀ y ∈ Icc 1 (2 * P), |B y| ≤ L) (hs : ∀ i ≤ U, A i = 0 ∧ B i = 0) :
    ‖boxSum P (Icc 1 (2 * P)) A B z‖ ≤ 16 * L ^ 3 * P / Q := by
  let small (i : ℕ) := if i ≤ M then A i else 0
  let large (i : ℕ) := if i ≤ M then 0 else A i
  have he : boxSum P (Icc 1 (2 * P)) A B z =
      boxSum P (Icc 1 (2 * P)) small B z + boxSum P (Icc 1 (2 * P)) B large z := by
    rw [swap_box P B large]
    unfold boxSum
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ≤ M <;> simp [small, large, hi]
  have hc := log_count hl'
  have h₁ : ‖boxSum P (Icc 1 (2 * P)) small B z‖ ≤ 8 * L ^ 3 * P / Q := by
    refine dyadic hz hn hl hq hU hc ?_ hb ?_ ?_
    · intro i hi
      unfold small
      split
      · exact ha i hi
      · simpa using hl
    · intro i hi
      simp [small, (hs i hi).1]
    · intro i j hi _
      left
      simp [small, show ¬i ≤ M by omega]
  have h₂ : ‖boxSum P (Icc 1 (2 * P)) B large z‖ ≤ 8 * L ^ 3 * P / Q := by
    refine dyadic hz hn hl hq hU hc hb ?_ (fun i hi => (hs i hi).2) ?_
    · intro i hi
      unfold large
      split
      · simpa using hl
      · exact ha i hi
    · intro i j hi hij
      right
      have hj : j ≤ M := by
        by_contra! h
        have he : 2 * M * M < i * j := Nat.mul_lt_mul_of_le_of_lt hi.le h (by omega)
        rw [mul_assoc, ← sq, ← hp] at he
        exact hij.not_gt he
      simp [large, hj]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

end MathlibExt.NumberTheory.SquarefreeBinomial
