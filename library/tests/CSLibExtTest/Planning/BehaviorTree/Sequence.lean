/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.BehaviorTree.Sequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A two-phase counter as a sequence of finite-time-successful trees

Both children count up by one at each tick. The first succeeds from `2` on and the second from
`4` on, so the first child's success region `{x | 2 ≤ x}` is the second child's region of
attraction `{2, 3}` together with its success region `{x | 4 ≤ x}`. Each child needs at most two
ticks, so the sequence is finite time successful on `{0, 1, 2, 3}` within four ticks, and succeeds
exactly from `4` on.
-/

open Cslib.Planning.BehaviorTree

namespace CSLibExtTest.BehaviorTree.Sequence

variable (δ : TimeStep)

/-- Count up, succeeding from `n` on. -/
private def countUp (n : ℕ) : Tree ℕ δ where
  next x := x + 1
  status x := if n ≤ x then .success else .running

private theorem countUp_stateAt (n x k : ℕ) : (countUp δ n).stateAt x k = x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Tree.stateAt, Function.iterate_succ_apply', ← Tree.stateAt, ih]
    rfl

private theorem countUp_mem_region_success (n x : ℕ) :
    x ∈ (countUp δ n).region .success ↔ n ≤ x := by
  by_cases h : n ≤ x <;> simp [countUp, h]

private theorem countUp_mem_region_running (n x : ℕ) :
    x ∈ (countUp δ n).region .running ↔ x < n := by
  by_cases h : n ≤ x
  · have hx : ¬ x < n := by omega
    simp [countUp, h, hx]
  · have hx : x < n := by omega
    simp [countUp, h, hx]

-- From `x ∈ [m, n)`, counting up succeeds after `n - x ≤ n - m` ticks, staying in `[m, n)`.
private theorem countUp_reach (m n x : ℕ) (hx : m ≤ x ∧ x < n) :
    ∃ k : ℕ, sampleTime δ 0 k ≤ ((n - m : ℕ) : ℝ) * δ.val ∧
      (countUp δ n).stateAt x k ∈ (countUp δ n).region .success ∧
      ∀ j < k, (countUp δ n).stateAt x j ∈ {y | m ≤ y ∧ y < n} := by
  refine ⟨n - x, ?_, ?_, fun j hj => ?_⟩
  · simp only [sampleTime, zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - x ≤ n - m))
      δ.property.le
  · rw [countUp_stateAt, countUp_mem_region_success]
    omega
  · rw [countUp_stateAt]
    exact ⟨by omega, by omega⟩

/-- The sequence of the two counters is finite time successful on `{0, 1, 2, 3}`. -/
example : (Tree.sequence (countUp δ 2) (countUp δ 4)).FiniteTimeSuccessful
    ({x | 0 ≤ x ∧ x < 2} ∪ {x | 2 ≤ x ∧ x < 4}) := by
  refine (Tree.sequence_finiteTimeSuccessful (countUp δ 2) (countUp δ 4) {x | 0 ≤ x ∧ x < 2}
    {x | 2 ≤ x ∧ x < 4} (((2 - 0 : ℕ) : ℝ) * δ.val) (((4 - 2 : ℕ) : ℝ) * δ.val)
    (mul_nonneg (Nat.cast_nonneg _) δ.property.le) (mul_nonneg (Nat.cast_nonneg _) δ.property.le)
    (fun x hx => (countUp_mem_region_running δ 2 x).mpr hx.2) (countUp_reach δ 0 2)
    (fun x hx => (countUp_mem_region_running δ 4 x).mpr hx.2) (countUp_reach δ 2 4) ?_).1
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, countUp_mem_region_success]
  omega

/-- Within four ticks: the time bound is the sum `2δ + 2δ` of the children's bounds, and the
sequence succeeds exactly from `4` on. -/
example : (∀ x ∈ {x | 0 ≤ x ∧ x < 2} ∪ {x | 2 ≤ x ∧ x < 4}, ∃ k : ℕ,
      sampleTime δ 0 k ≤ 2 * δ.val + 2 * δ.val ∧
      (Tree.sequence (countUp δ 2) (countUp δ 4)).stateAt x k ∈
        (Tree.sequence (countUp δ 2) (countUp δ 4)).region .success ∧
      ∀ j < k, (Tree.sequence (countUp δ 2) (countUp δ 4)).stateAt x j ∈
        {x | 0 ≤ x ∧ x < 2} ∪ {x | 2 ≤ x ∧ x < 4}) ∧
    (Tree.sequence (countUp δ 2) (countUp δ 4)).region .success = {x | 4 ≤ x} := by
  have hS : (countUp δ 2).region .success =
      {x | 2 ≤ x ∧ x < 4} ∪ (countUp δ 4).region .success := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, countUp_mem_region_success]
    omega
  obtain ⟨-, hbound, hsucc, hinter⟩ := Tree.sequence_finiteTimeSuccessful (countUp δ 2)
    (countUp δ 4) {x | 0 ≤ x ∧ x < 2} {x | 2 ≤ x ∧ x < 4} (((2 - 0 : ℕ) : ℝ) * δ.val)
    (((4 - 2 : ℕ) : ℝ) * δ.val) (mul_nonneg (Nat.cast_nonneg _) δ.property.le)
    (mul_nonneg (Nat.cast_nonneg _) δ.property.le)
    (fun x hx => (countUp_mem_region_running δ 2 x).mpr hx.2) (countUp_reach δ 0 2)
    (fun x hx => (countUp_mem_region_running δ 4 x).mpr hx.2) (countUp_reach δ 2 4) hS
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, hks, hpre⟩ := hbound x hx
    refine ⟨k, ?_, hks, hpre⟩
    norm_num at hk ⊢
    linarith
  · rw [hsucc, hinter]
    ext x
    exact countUp_mem_region_success δ 4 x

end CSLibExtTest.BehaviorTree.Sequence
