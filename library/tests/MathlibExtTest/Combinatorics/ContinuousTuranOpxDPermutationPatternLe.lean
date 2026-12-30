/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDPermutationPatternLe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the upper bound on higher-dimensional permutation-type patterns

Three equally spaced points on a line have bounded continuous Turán numbers; this test uses the
hypothesis on consecutive gaps. A planar antidiagonal grows at most linearly. A cyclic
permutation pattern of three points in space grows at most quadratically.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDPermutationPatternLe

open MetaMathlibExt

private noncomputable def threePoints : Finset (Fin 1 → ℝ) :=
  {fun _ => 0, fun _ => 1, fun _ => 2}

private theorem threePoints_card : threePoints.card = 3 := by
  rw [threePoints, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have := congrFun h 0
    norm_num at this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have := congrFun h 0 <;> norm_num at this

/-- On the line, three points with unit gaps give a bound that does not depend on `n`. -/
example : ∃ K : ℝ, ∀ n : ℕ, opxD 1 n (threePoints : Set (Fin 1 → ℝ)) ≤ K := by
  obtain ⟨C, hC⟩ := opxD_permutation_pattern_le 1
  obtain ⟨K, hK⟩ := hC 1 one_pos
  refine ⟨K * 2 ^ (C * 3), fun n => ?_⟩
  have h := hK threePoints ?_ ?_ n
  · rw [threePoints_card] at h
    calc _ ≤ _ := h
      _ = K * 2 ^ (C * 3) := by norm_num
  · intro i p hp q hq hpq
    simp only [threePoints, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | rfl | (norm_num at hpq)
  · intro i p hp q hq hlt hnone
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | (norm_num at hlt; done)
        | (norm_num; done)
        | exact absurd ⟨by norm_num, by norm_num⟩ (hnone (fun _ => 1) (by simp [threePoints]))

private noncomputable def antidiagonal : Finset (Fin 2 → ℝ) := {![0, 1], ![1, 0]}

private theorem antidiagonal_card : antidiagonal.card = 2 := by
  rw [antidiagonal, Finset.card_pair]
  intro h
  have := congrFun h 0
  norm_num at this

private theorem antidiagonal_coord : ∀ p ∈ antidiagonal, ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
  intro p hp i
  simp only [antidiagonal, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> fin_cases i <;> norm_num

/-- In the plane, the antidiagonal pattern has continuous Turán numbers `O(n)`. -/
example : ∃ K : ℝ, ∀ n : ℕ, opxD 2 n (antidiagonal : Set (Fin 2 → ℝ)) ≤ K * n := by
  obtain ⟨C, hC⟩ := opxD_permutation_pattern_le 2
  obtain ⟨K, hK⟩ := hC 1 one_pos
  refine ⟨K * 2 ^ (C * 2), fun n => ?_⟩
  have h := hK antidiagonal ?_ ?_ n
  · rw [antidiagonal_card] at h
    calc _ ≤ _ := h
      _ = K * 2 ^ (C * 2) * n := by norm_num
  · intro i p hp q hq hpq
    simp only [antidiagonal, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | rfl | (fin_cases i <;> norm_num at hpq)
  · intro i p hp q hq _ _
    have h1 := antidiagonal_coord p hp i
    have h2 := antidiagonal_coord q hq i
    linarith

private noncomputable def cyclic : Finset (Fin 3 → ℝ) := {![0, 1, 2], ![1, 2, 0], ![2, 0, 1]}

private theorem cyclic_card : cyclic.card = 3 := by
  rw [cyclic, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h
    have := congrFun h 0
    norm_num at this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have := congrFun h 0 <;> norm_num at this

private theorem cyclic_coord : ∀ p ∈ cyclic, ∀ i, 0 ≤ p i ∧ p i ≤ 2 := by
  intro p hp i
  simp only [cyclic, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;> norm_num

/-- In space, a cyclic permutation pattern of three points has continuous Turán numbers
`O(n ^ 2)`. -/
example : ∃ K : ℝ, ∀ n : ℕ, opxD 3 n (cyclic : Set (Fin 3 → ℝ)) ≤ K * n ^ 2 := by
  obtain ⟨C, hC⟩ := opxD_permutation_pattern_le 3
  obtain ⟨K, hK⟩ := hC 2 two_pos
  refine ⟨K * 2 ^ (C * 3), fun n => ?_⟩
  have h := hK cyclic ?_ ?_ n
  · rw [cyclic_card] at h
    calc _ ≤ _ := h
      _ = K * 2 ^ (C * 3) * n ^ 2 := by norm_num
  · intro i p hp q hq hpq
    simp only [cyclic, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | rfl | (fin_cases i <;> norm_num at hpq)
  · intro i p hp q hq _ _
    have h1 := cyclic_coord p hp i
    have h2 := cyclic_coord q hq i
    linarith

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDPermutationPatternLe
