/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Approximation.MinSumSetCoverGreedy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset
open Cslib.Algorithms.Lean.MinSumSetCover Cslib.Algorithms.Lean.MinSumSetCoverGreedy

namespace CSLibExtTest.Algorithms.Lean.MinSumSetCoverGreedy

/-! ## Copies of one check -/

-- Copies of one check of the same cost: every order is greedy.
theorem isGreedy_const {α : Type*} [DecidableEq α] (A : Finset α) (U : Finset α) (w : α → ℝ)
    (c : ℕ) (g : List ℕ) : IsGreedy (fun _ ↦ A) U w (fun _ ↦ c) g := by
  intro pre j post _ i _
  have h : ∀ k, residual (fun _ : ℕ ↦ A) U w (insert k pre.toFinset) =
      residual (fun _ : ℕ ↦ A) U w (insert j pre.toFinset) := by
    intro k
    simp only [residual, forall_mem_insert]
  rw [h i]

-- Answers `true` and `false` of weight `1`.
noncomputable def unitWeights : Bool → ℝ := fun _ ↦ 1

theorem unitWeights_nonneg : ∀ x ∈ (univ : Finset Bool), 0 ≤ unitWeights x :=
  fun _ _ ↦ zero_le_one

/-! ## No check -/

-- With no check, every answer costs `0`.
example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [] = 0 := by
  simp [prefixCost, elapsed]

example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [] ≤
    4 * prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [] :=
  (prefixCost_le_of_isGreedy _ _ _ _ unitWeights_nonneg (List.Perm.refl [])
    (isGreedy_const _ _ _ _ _)).2

/-! ## One check, and an answer that no check rejects -/

-- One check of cost `2` rejects `true`; no check rejects `false`. The order costs `2 + 2 = 4`,
-- and setting aside `false` (weight `1`, total cost `2`) leaves `2`.
example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [0] = 4 ∧
    residual (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights [0].toFinset = 1 := by
  constructor
  · simp [prefixCost, elapsed, unitWeights]
    norm_num
  · simp [residual, unitWeights]
    decide

example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [0] -
      ((([0] : List ℕ).map fun _ ↦ (2 : ℕ)).sum : ℝ) *
        residual (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights [0].toFinset ≤
    4 * (prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 2) [0] -
      ((([0] : List ℕ).map fun _ ↦ (2 : ℕ)).sum : ℝ) *
        residual (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights [0].toFinset) :=
  (prefixCost_le_of_isGreedy _ _ _ _ unitWeights_nonneg (List.Perm.refl [0])
    (isGreedy_const _ _ _ _ _)).1

/-! ## Two copies of the same check -/

-- Two copies of a check rejecting `true`: both orders are greedy and cost `1 + 2 = 3`.
example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 1) [0, 1] =
    3 := by
  simp [prefixCost, elapsed, unitWeights]
  norm_num

example : prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 1) [1, 0] ≤
    4 * prefixCost (fun _ : ℕ ↦ ({true} : Finset Bool)) univ unitWeights (fun _ ↦ 1) [0, 1] :=
  (prefixCost_le_of_isGreedy _ _ _ _ unitWeights_nonneg (List.Perm.swap 0 1 [])
    (isGreedy_const _ _ _ _ _)).2

/-! ## Rates measured on all the answers -/

-- Three copies: the order by the rates on all the answers costs `1 + 6/5 = 11/5`, the greedy
-- order `7/5`.
example : prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (List.range' 1 3 ++ [0]) = 11 / 5 ∧
    prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (1 :: 0 :: List.range' 2 2) = 7 / 5 := by
  have h := prefixCost_copies (n := 3) (by norm_num)
  refine ⟨?_, h.2.2.1.2.2⟩
  rw [h.2.1]
  norm_num

-- With a single copy the two orders coincide up to the last check: `1 + 2/5 = 7/5`.
example : prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (List.range' 1 1 ++ [0]) = 7 / 5 := by
  rw [(prefixCost_copies (n := 1) le_rfl).2.1]
  norm_num

-- Ten copies: every order costs at least `7/5`, while the order by the rates costs `5`.
example : prefixCost copyChecks univ copyWeights (fun _ ↦ 1) (List.range' 1 10 ++ [0]) = 5 ∧
    ∀ l : List ℕ, l.Perm (List.range' 1 10 ++ [0]) →
      7 / 5 ≤ prefixCost copyChecks univ copyWeights (fun _ ↦ 1) l := by
  have h := prefixCost_copies (n := 10) (by norm_num)
  refine ⟨?_, h.2.2.2⟩
  rw [h.2.1]
  norm_num

/-! ## A greedy order that is not the best -/

theorem fiveWeights_nonneg : ∀ x ∈ (univ : Finset (Fin 5)), 0 ≤ fiveWeights x := by
  intro x _
  fin_cases x <;> simp [fiveWeights]

-- The greedy order costs `19`, the order `0, 2, 1, 3` costs `18`, and `19 ≤ 4 · 18`.
example : prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [3, 2, 0, 1] ≤
    4 * prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [0, 2, 1, 3] :=
  (prefixCost_le_of_isGreedy _ _ _ _ fiveWeights_nonneg (by decide)
    prefixCost_fiveChecks.1.1).2

example : prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [0, 2, 1, 3] <
    prefixCost fiveChecks univ fiveWeights (fun _ ↦ 1) [3, 2, 0, 1] := by
  rw [prefixCost_fiveChecks.2.1, prefixCost_fiveChecks.2.2]
  norm_num

-- The order `0, 2, 1, 3` is not greedy.
example : ¬ IsGreedy fiveChecks univ fiveWeights (fun _ ↦ 1) [0, 2, 1, 3] := fun h ↦ by
  have := prefixCost_fiveChecks.1.2 [0, 2, 1, 3] (by decide) h
  simp at this

end CSLibExtTest.Algorithms.Lean.MinSumSetCoverGreedy
