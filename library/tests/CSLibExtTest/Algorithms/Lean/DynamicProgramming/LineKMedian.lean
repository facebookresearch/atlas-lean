/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-! With at most two facilities, two heavy clients force the facility set at any cost below
three distance units. -/

namespace Cslib.Algorithms.Lean.LineKMedian.Tests

open Finset

private def p : Fin 5 → ℤ := ![-4,-3,0,7,8]
private def w : Fin 5 → ℕ := ![1,5,0,2,4]

-- This lower bound uses the weights and arbitrary assignments, independently of the DP.
example {S : Finset (Fin 5)} (a : Fin 5 → Fin 5) (room : S.card ≤ 2) (valid : ∀ i, a i ∈ S) :
    3 ≤ assignmentCost p w a := by
  by_contra! lower
  have bound (i) : price p w i (a i) ≤ 2 := by
    have h : price p w i (a i) ≤ assignmentCost p w a :=
      single_le_sum (fun j _ => Nat.zero_le (price p w j (a j))) (mem_univ i)
    omega
  have one := (by decide : ∀ j : Fin 5, price p w 1 j ≤ 2 → j = 1) (a 1) (bound 1)
  have four := (by decide : ∀ j : Fin 5, price p w 4 j ≤ 2 → j = 4) (a 4) (bound 4)
  have both : ({1,4} : Finset (Fin 5)) = S := eq_of_subset_of_card_le
    (insert_subset (one ▸ valid 1) (singleton_subset_iff.mpr (four ▸ valid 4)))
    (by simpa using room)
  have l := (by decide : ∀ j ∈ ({1,4} : Finset (Fin 5)), 1 ≤ price p w 0 j) (a 0) (both ▸ valid 0)
  have r := (by decide : ∀ j ∈ ({1,4} : Finset (Fin 5)), 2 ≤ price p w 3 j) (a 3) (both ▸ valid 3)
  have h : ∑ j ∈ ({0,3} : Finset (Fin 5)), price p w j (a j) ≤ assignmentCost p w a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (by decide : (0 : Fin 5) ≠ 3)] at h; omega

private def check : IO Unit := do
  let some (v,B) := solve p w 2 | throw (IO.userError "weighted five-site case rejected")
  unless v == 3 && facilities B == {1,4} &&
      (List.finRange 5).all (fun i => assigned B i ∈ facilities B) do
    throw (IO.userError "wrong centers, cost, or original client assignment")
  unless (solve p w 0).isNone && (solve p w 1000).map Prod.fst == some 0 do
    throw (IO.userError "zero and oversized budgets")
  unless (solve (![(0 : ℤ),-1]) (fun _ => 0) 1).isNone do throw (IO.userError "unsorted input")
  unless solve (fun i : Fin 0 => i.elim0) (fun _ => 0) 0 == some (0,[]) do
    throw (IO.userError "empty data need no center")

#eval check

end Cslib.Algorithms.Lean.LineKMedian.Tests
