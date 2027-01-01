/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicLosslessLengthTails
import Mathlib.Tactic.NormNum

open InformationTheory Finset
open scoped ENNReal

-- Four equally likely symbols: only three binary strings have length at most one.
-- Any injective compressor must spend at least two bits with probability at least 1/4.
example (c : ℕ → ℕ) (hc : Function.Injective c) :
    (4:ℝ≥0∞)⁻¹ ≤ ∑' i, if 1 < Nat.log 2 (c i+1) then
      (if i < 4 then (4:ℝ≥0∞)⁻¹ else 0) else 0 := by
  let p := fun i : ℕ => if i<4 then (4:ℝ≥0∞)⁻¹ else 0
  have mono : Antitone p := by
    intro i j h;dsimp only [p];split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have pn : ∑' i,p i=1 := by
    rw [tsum_eq_sum (s := range 4) (fun i hi => by simp [p, show ¬i<4 by simpa using hi])]
    have e : (∑ i ∈ range 4,p i) = ∑ _i ∈ range 4,(4:ℝ≥0∞)⁻¹ :=
      sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
    rw [e,sum_const,card_range,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h := (dyadic_lossless_length_tails p mono pn).1 c hc 1
  have z : (∑' i : ℕ, if 2^(1+1) ≤ i+1 then p i else 0) = (4:ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single 3]
    · norm_num [p]
    · intro j hj
      change (if 4 ≤ j+1 then (if j<4 then _ else 0) else 0) = 0
      split_ifs <;> first | rfl | omega
  change (∑' i : ℕ, if 2^(1+1) ≤ i+1 then p i else 0) ≤ _ at h
  rw [z] at h;exact h

-- String lengths change at the indices where `j + 1` reaches a power of two.
example : Nat.log 2 (2 + 1) = 1 ∧ Nat.log 2 (3 + 1) = 2 ∧ Nat.log 2 (6 + 1) = 2 ∧
    Nat.log 2 (7 + 1) = 3 := by
  decide

private noncomputable def four (i : ℕ) : ℝ≥0∞ := if i < 4 then (4:ℝ≥0∞)⁻¹ else 0

private lemma four_antitone : Antitone four := by
  intro i j h; dsimp only [four]; split_ifs <;> first | exact le_rfl | exact zero_le | omega

private lemma four_tsum_ite (P : ℕ → Prop) [DecidablePred P] :
    (∑' i, if P i then four i else 0) = ∑ i ∈ range 4, if P i then (4:ℝ≥0∞)⁻¹ else 0 := by
  rw [tsum_eq_sum (s := range 4) (fun i hi => by simp [four, show ¬i<4 by simpa using hi])]
  refine sum_congr rfl fun i hi => ?_
  simp [four, mem_range.mp hi]

private lemma four_sum : ∑' i, four i = 1 := by
  have := four_tsum_ite (fun _ => True)
  simp only [ite_true] at this
  rw [this, sum_const, card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma four_tail (k : ℕ) :
    (∑' i, if 2^(k+1) ≤ i+1 then four i else 0) =
      if k = 0 then 3 * (4:ℝ≥0∞)⁻¹ else if k = 1 then (4:ℝ≥0∞)⁻¹ else 0 := by
  rw [four_tsum_ite]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rcases k with _ | _ | k
  · norm_num; ring
  · norm_num
  · have h : 8 ≤ 2 ^ (k + 2 + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [show ¬ 2 ^ (k + 2 + 1) ≤ 0 + 1 by omega, show ¬ 2 ^ (k + 2 + 1) ≤ 1 + 1 by omega,
      show ¬ 2 ^ (k + 2 + 1) ≤ 2 + 1 by omega, show ¬ 2 ^ (k + 2 + 1) ≤ 3 + 1 by omega]
    simp

-- Four equally likely symbols: the identity has tails 3/4, 1/4 and 0 at cutoffs 0, 1 and 2,
-- its mean length is 1, and 1 is the least mean length over injective assignments.
example :
    (∑' i, if 2^(0+1) ≤ i+1 then four i else 0) = 3/4 ∧
      (∑' i, if 2^(1+1) ≤ i+1 then four i else 0) = 1/4 ∧
      (∑' i, if 2^(2+1) ≤ i+1 then four i else 0) = 0 ∧
      (∑' i, four (id i) * (Nat.log 2 (id i + 1) : ℝ≥0∞)) = 1 ∧
      IsLeast {z | ∃ c : ℕ → ℕ, Function.Injective c ∧
        (∑' i, four i * (Nat.log 2 (c i + 1) : ℝ≥0∞)) = z} 1 := by
  obtain ⟨-, hmean, hleast⟩ := dyadic_lossless_length_tails four four_antitone four_sum
  have tails : (∑' k, ∑' i, if 2^(k+1) ≤ i+1 then four i else 0) = 1 := by
    simp_rw [four_tail]
    rw [tsum_eq_sum (s := range 2) (fun k hk => by
      simp at hk; simp [show k ≠ 0 by omega, show k ≠ 1 by omega])]
    simp only [sum_range_succ, sum_range_zero, zero_add, ite_true, one_ne_zero, ite_false]
    rw [← add_one_mul, show (3:ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [four_tail]; simp only [ite_true]; rw [div_eq_mul_inv]
  · rw [four_tail]; simp only [one_ne_zero, ite_false, ite_true]; rw [one_div]
  · rw [four_tail]; simp
  · exact hmean.trans tails
  · simpa only [tails] using hleast
