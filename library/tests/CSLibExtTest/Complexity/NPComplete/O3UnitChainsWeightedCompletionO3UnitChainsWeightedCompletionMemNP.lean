/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionO3UnitChainsWeightedCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! # Tests for three-machine unit-time open-shop NP membership -/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

open BitstringEncoding
open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

private def chain (bound : ℕ) : F3UnitChainsWeightedCompletionInstance :=
  ([2, 3], [(0, 1)], bound)

private theorem chain_wellFormed (bound : ℕ) : WellFormed (chain bound) := by
  simp only [WellFormed, chain]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' : e = (0, 1) := List.mem_singleton.mp he
    subst e
    decide
  · intro e he f hf _
    exact (List.mem_singleton.mp he).trans (List.mem_singleton.mp hf).symm
  · intro e he f hf _
    exact (List.mem_singleton.mp he).trans (List.mem_singleton.mp hf).symm
  · intro j h
    have hlt : ∀ a b, Relation.TransGen (fun i k : ℕ => (i, k) ∈ [(0, 1)]) a b → a < b := by
      intro a b hab
      induction hab with
      | single e =>
        simp only [List.mem_singleton, Prod.mk.injEq] at e
        omega
      | tail _ e ih =>
        simp only [List.mem_singleton, Prod.mk.injEq] at e
        omega
    exact (lt_irrefl j) (hlt j j h)

-- The jobs run in different machine orders and meet the bound with equality.
private theorem chain_feasible : O3UnitChainsWeightedCompletionFeasible (chain 24) := by
  let s : Fin 3 → Fin 2 → ℕ := fun k j => if j = 0 then 2 - k.val else 3 + k.val
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  · intro j k l
    fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  · intro i j e k l
    change ((i.val, j.val) ∈ [(0, 1)]) at e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> revert e <;> decide
  · decide

private theorem chain_zero_infeasible : ¬ O3UnitChainsWeightedCompletionFeasible (chain 0) := by
  rintro ⟨s, _, hs⟩
  let j : Fin (chain 0).1.length := ⟨0, by decide⟩
  let C := completionTime (fun _ _ => 1) (fun j k => s k j)
  have hj : (chain 0).1.get j * C j ≤ 0 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hs
  have ht : s 0 j + 1 ≤ C j :=
    Finset.le_sup (f := fun k => s k j + 1) (Finset.mem_univ 0)
  change 2 * C j ≤ 0 at hj
  omega

private def repeatedArc : F3UnitChainsWeightedCompletionInstance :=
  ([2, 3], [(0, 1), (0, 1)], 24)

private theorem repeatedArc_not_wellFormed : ¬ WellFormed repeatedArc :=
  fun h => (show ¬ repeatedArc.2.1.Nodup by decide) h.1

example : ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime r ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 24)).length ∧
      r (bitEncode (chain 24), w)) ∧
    (∀ x ∈ [[], bitEncode (chain 0), bitEncode repeatedArc],
      ∀ w : List Bool, w.length ≤ p.eval x.length → r (x, w) = false) := by
  classical
  obtain ⟨p, r, hr, hs⟩ := o3UnitChainsWeightedCompletion_mem_NP
  refine ⟨p, r, hr, (hs _).mp ?_, ?_⟩
  · simp [o3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, chain_wellFormed, chain_feasible]
  · intro x hx w hw
    cases h : r (x, w)
    · rfl
    · have hdec := (hs x).mpr ⟨w, hw, h⟩
      have he : bitDecode (α := F3UnitChainsWeightedCompletionInstance) [] = none := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        simp [o3UnitChainsWeightedCompletionDec, he, bitDecode_bitEncode,
          chain_zero_infeasible, repeatedArc_not_wellFormed] at hdec

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
