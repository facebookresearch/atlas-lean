/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing.ProbeBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Cslib.Algorithms.Lean.OpenAddressingProbeBoundTests

open OpenAddressing

/-- Boundary check: with no occupied slots, no permutation has
its first probe occupied, so the count is `0 ≤ 2! * 0`. -/
example : ((Finset.univ.filter (fun π : Equiv.Perm (Fin 2) =>
      ∀ i : Fin 2, (i : ℕ) < 1 → π i ∈ (∅ : Finset (Fin 2)))).card : ℝ) ≤
    (Nat.factorial 2 : ℝ) * (((∅ : Finset (Fin 2)).card : ℝ) / 2) ^ 1 := by
  have h := first_k_probes_bound (∅ : Finset (Fin 2)) (by norm_num) 1
  simpa using h

-- Two of four slots occupied. For an absent key, all 24 permutations take at least one
-- probe, 12 take at least two, and 4 take three. None takes four. Hence mean 5/3, not the
-- with-replacement geometric mean 2; the final empty slot is part of the cost.
private def probe (_ : ℕ) (j : ℕ) : Fin 4 := ⟨j % 4, Nat.mod_lt _ (by decide)⟩
private def halfFull : OpenAddressing ℕ Unit 4 probe :=
  ⟨#v[some (0, ()), none, some (2, ()), none]⟩

private theorem absent : ∀ v, ¬ Stored halfFull 7 v := by
  rintro v ⟨j, hj⟩
  cases v; revert hj; fin_cases j <;> decide

private def surviving (k : ℕ) := (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) ↦
  ∀ i : Fin 4, i.val < k → (halfFull.slots.get (π i)).isSome)).card

example : (TimeM.expectedTime (lookupWithProbeOrder halfFull 7 (by decide))
    (TimeM.uniformPermutation (List.finRange 4))).toReal = 5 / 3 := by
  rw [expected_probes_tail_sum halfFull 7 (by decide) absent]
  change (∑ k ∈ Finset.range 4, (surviving k : ℝ) / (Nat.factorial 4 : ℝ)) = _
  have h : surviving 0 = 24 ∧ surviving 1 = 12 ∧ surviving 2 = 4 ∧ surviving 3 = 0 := by decide
  norm_num [Finset.sum_range_succ, h.1, h.2.1, h.2.2.1, h.2.2.2, Nat.factorial]

-- On a permutation that visits both occupied slots first, the third probe stops the search.
example : (lookupWithProbeOrder halfFull 7 (by decide) [0, 2, 1, 3]).time = 3 := by decide
example : (lookupWithProbeOrder halfFull 7 (by decide) [1, 2, 0, 3]).time = 1 := by decide

-- The absent-key hypothesis matters: a stored key can stop at its own occupied slot.
example : (lookupWithProbeOrder halfFull 0 (by decide) [0, 2, 1, 3]).time = 1 := by decide

-- A full table is outside the infinite geometric bound's scope, but its budget cap remains exact.
private def full : OpenAddressing ℕ Unit 4 probe := ⟨Vector.replicate 4 (some (2, ()))⟩
example (π : Equiv.Perm (Fin 4)) :
    (lookupWithProbeOrder full 7 (by decide) (List.ofFn π)).time = 4 := by
  have ha : ∀ v, ¬ Stored full 7 v := by
    rintro _ ⟨j, hj⟩; simp [full, Vector.get] at hj
  have lo := (lookupWithProbeOrder_time_gt_iff full 7 (by decide) ha π 3).2
    ⟨by decide, fun i _ ↦ by simp [full, Vector.get]⟩
  exact Nat.le_antisymm (min_le_left ..) lo

-- One empty slot, no bindings: the bound includes the first probe rather than zero.
example (order : List (Fin 1)) :
    (lookupWithProbeOrder (empty : OpenAddressing ℕ Unit 1 (fun _ _ ↦ 0))
      7 (by decide) order).time = 1 := by
  simp [lookupWithProbeOrder, empty, Vector.get]

end Cslib.Algorithms.Lean.OpenAddressingProbeBoundTests
