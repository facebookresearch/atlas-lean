/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedySquarefreeNormAndLowerDensity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Tests for squarefree norms and the lower density of the quaternion greedy set

Quaternions of norm `2` (integral coordinates) and of norm `3` (half-integral coordinates) lie in
the quaternion greedy set, and its lower density exceeds `1 / 2`.
-/

namespace MathlibExtTest.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedySquarefreeNormAndLowerDensity

set_option quotPrecheck false in
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)

set_option quotPrecheck false in
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)

set_option quotPrecheck false in
local notation "IsQuaternionGreedy" Gq:max => ∀ q : Quaternion ℚ, q ∈ Gq ↔
  (q ∈ 𝐇 ∧ q ≠ 0 ∧ ¬ ∃ a ∈ Gq, ∃ r ∈ 𝐇, r ≠ 0 ∧ Quaternion.normSq r ≠ 1 ∧
    a * r ∈ Gq ∧ q = a * r ^ 2)

/-- `1 + i` has norm `2`, so it lies in the quaternion greedy set. -/
example (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq) :
    (⟨1, 1, 0, 0⟩ : Quaternion ℚ) ∈ Gq := by
  refine (MetaMathlibExt.quaternionGreedy_squarefree_norm_and_lowerDensity Gq hGq).1 _
    (Or.inl ⟨1, 1, 0, 0, by norm_num⟩) ⟨2, Nat.prime_two.squarefree, ?_⟩
  rw [Quaternion.normSq_def']
  norm_num

/-- `(3 + i + j + k) / 2` has norm `3`, so it lies in the quaternion greedy set. -/
example (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq) :
    (⟨3 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : Quaternion ℚ) ∈ Gq := by
  refine (MetaMathlibExt.quaternionGreedy_squarefree_norm_and_lowerDensity Gq hGq).1 _
    (Or.inr ⟨1, 0, 0, 0, by norm_num⟩) ⟨3, Nat.prime_three.squarefree, ?_⟩
  rw [Quaternion.normSq_def']
  norm_num

/-- The lower density of the quaternion greedy set exceeds `1 / 2`, using `ζ(3) ≤ ζ(2) = π² / 6`
and `π < 3.15`. -/
example (Gq : Set (Quaternion ℚ)) (hGq : IsQuaternionGreedy Gq) :
    (1 / 2 : ℝ) < Filter.liminf (fun N : ℕ =>
      ((Set.ncard (Gq ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))) Filter.atTop := by
  have h := (MetaMathlibExt.quaternionGreedy_squarefree_norm_and_lowerDensity Gq hGq).2
  have hs2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hz2 : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq,
      (Real.summable_one_div_nat_pow.mpr one_lt_two).tsum_eq_zero_add]
    simp
  have hs3 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3 := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  have hle : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
    refine hs3.tsum_le_tsum (fun n => ?_) hs2
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3)])
  have hpos : 0 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    hs3.tsum_pos (fun n => by positivity) 0 (by norm_num)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hbound : 7 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 < 120 := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
    calc 7 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
        ≤ 7 * Real.pi ^ 2 * (Real.pi ^ 2 / 6) := by
          rw [← hz2]
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ < 120 := by nlinarith
  refine lt_of_lt_of_le ?_ h
  rw [lt_div_iff₀ (by positivity)]
  linarith

end MathlibExtTest.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedySquarefreeNormAndLowerDensity
