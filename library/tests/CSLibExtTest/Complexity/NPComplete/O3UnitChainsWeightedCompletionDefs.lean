/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : F3UnitChainsWeightedCompletionInstance) :
    o3UnitChainsWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ O3UnitChainsWeightedCompletionFeasible i := by
  simp [o3UnitChainsWeightedCompletionDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger job form no cycle. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun i j => (i, j) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- No arcs form chains on any number of jobs. -/
private theorem chains_nil (n : ℕ) : F3UnitChainsLateJobs.ChainsWellFormed n [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩

/-- The single arc `0 → 1` forms a chain on two jobs. -/
private theorem chains_arc : F3UnitChainsLateJobs.ChainsWellFormed 2 [(0, 1)] :=
  ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩

/-- The completion time of a job is at least the end of each of its operations. -/
private theorem le_completion {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n) (k : Fin 3) :
    σ k j + 1 ≤ completionTime (fun _ _ => 1) (fun j k => σ k j) j :=
  Finset.le_sup (f := fun s => σ s j + 1) (Finset.mem_univ k)

/-- A job's three unit operations start at different times, so it completes at `3` or later. -/
private theorem three_le {n : ℕ} (σ : Fin 3 → Fin n → ℕ) (j : Fin n)
    (hj : Function.Injective fun k => σ k j) :
    3 ≤ completionTime (fun _ _ => 1) (fun j k => σ k j) j := by
  have h01 : σ 0 j ≠ σ 1 j := hj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 : σ 0 j ≠ σ 2 j := hj.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 : σ 1 j ≠ σ 2 j := hj.ne (show (1 : Fin 3) ≠ 2 by decide)
  have := le_completion σ j 0
  have := le_completion σ j 1
  have := le_completion σ j 2
  omega

/-- One job runs its 3 unit operations back to back from time `0` and meets the bound:
accepted. -/
example : o3UnitChainsWeightedCompletionDec
    (bitEncode (([1], [], 3) : F3UnitChainsWeightedCompletionInstance)) = true := by
  have hw : WellFormed (([1], [], 3) : F3UnitChainsWeightedCompletionInstance) := chains_nil 1
  have hf : O3UnitChainsWeightedCompletionFeasible ([1], [], 3) := by
    refine ⟨![![0], ![1], ![2]], ?_, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- A job of weight `1` completes at time `3` at the earliest, which exceeds the bound `2`:
the well-formed instance is rejected. -/
example : WellFormed (([1], [], 2) : F3UnitChainsWeightedCompletionInstance) ∧
    o3UnitChainsWeightedCompletionDec
    (bitEncode (([1], [], 2) : F3UnitChainsWeightedCompletionInstance)) = false := by
  have hf : ¬ O3UnitChainsWeightedCompletionFeasible ([1], [], 2) := by
    rintro ⟨σ, hS, hc⟩
    have hb := three_le σ ⟨0, by decide⟩ (hS.2.1 ⟨0, by decide⟩)
    simp at hb hc
    omega
  exact ⟨chains_nil _, by simp [o3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, hf]⟩

/-- Without a chain, two jobs share the machines in a Latin square and both meet the bound. -/
example : O3UnitChainsWeightedCompletionFeasible ([1, 1], [], 6) := by
  refine ⟨![![0, 1], ![1, 2], ![2, 0]], ?_, by decide⟩
  unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
    UnitFlowShopPrecedenceMakespan.Prec
  decide

/-- With the chain `0 → 1`, job `1` starts only after job `0` completes, so the bound fails:
the well-formed instance is rejected. -/
example : WellFormed (([1, 1], [(0, 1)], 6) : F3UnitChainsWeightedCompletionInstance) ∧
    o3UnitChainsWeightedCompletionDec
    (bitEncode (([1, 1], [(0, 1)], 6) : F3UnitChainsWeightedCompletionInstance)) = false := by
  have hf : ¬ O3UnitChainsWeightedCompletionFeasible ([1, 1], [(0, 1)], 6) := by
    rintro ⟨σ, hS, hc⟩
    have hp : ∀ k k' : Fin 3, σ k ⟨0, by decide⟩ + 1 ≤ σ k' ⟨1, by decide⟩ := fun k k' =>
      hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [UnitFlowShopPrecedenceMakespan.Prec]) k k'
    have hb := three_le σ ⟨0, by decide⟩ (hS.2.1 ⟨0, by decide⟩)
    have c0 : completionTime (fun _ _ => 1) (fun j k => σ k j) ⟨0, by decide⟩ ≤ σ 0 ⟨1,
        by decide⟩ :=
      Finset.sup_le fun k _ => hp k 0
    have c1 := le_completion σ ⟨1, by decide⟩ 0
    simp [Fin.sum_univ_succ] at hb c0 c1 hc
    omega
  exact ⟨chains_arc, by simp [o3UnitChainsWeightedCompletionDec, bitDecode_bitEncode, hf]⟩

/-- An arc naming a missing job is malformed, although no schedule ever reads it. -/
example : O3UnitChainsWeightedCompletionFeasible ([1], [(0, 5)], 3) ∧
    ¬ WellFormed (([1], [(0, 5)], 3) : F3UnitChainsWeightedCompletionInstance) := by
  refine ⟨?_, ?_⟩
  · refine ⟨![![0], ![1], ![2]], ?_, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  rintro ⟨-, h, -⟩
  exact absurd (h (0, 5) (by simp)).2 (by decide)

/-- A self-loop arc is a cycle, so it is malformed. -/
example : ¬ WellFormed (([1], [(0, 0)], 3) : F3UnitChainsWeightedCompletionInstance) := fun h =>
  h.2.2.2.2 0 (Relation.TransGen.single (by simp))

/-- A lone continuation bit is a truncated instance encoding. -/
example : o3UnitChainsWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := F3UnitChainsWeightedCompletionInstance) [true] = none := rfl
  simp [o3UnitChainsWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
