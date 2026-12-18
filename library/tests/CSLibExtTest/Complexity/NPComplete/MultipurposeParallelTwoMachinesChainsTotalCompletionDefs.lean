/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MultipurposeParallelTwoMachinesChainsMakespan
  (MultipurposeParallelTwoMachinesChainsMakespanInstance WellFormed)
open MultipurposeParallelPrecedenceTotalCompletion
  (MultipurposeParallelPrecedenceTotalCompletionFeasible)
open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelTwoMachinesChainsMakespanInstance) :
    multipurposeParallelTwoMachinesChainsTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs give no path of pairs. -/
private theorem not_transGen_nil {n : ℕ} (x y : Fin n) :
    ¬ Relation.TransGen (UnitFlowShopPrecedenceMakespan.Prec []) x y := fun h => by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
  simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- Two machines, two unit jobs eligible on machines `e₀` and `e₁`, no pairs, and the bound
`K`. -/
private abbrev two (e₀ e₁ K : ℕ) : MultipurposeParallelTwoMachinesChainsMakespanInstance :=
  ((2, [[(1, [e₀])], [(1, [e₁])]], K), [])

/-- `two e₀ e₁ K` is well formed for machines `1` and `2`. -/
private theorem two_wellFormed (e₀ e₁ K : ℕ) (h₀ : e₀ = 1 ∨ e₀ = 2) (h₁ : e₁ = 1 ∨ e₁ = 2) :
    WellFormed (two e₀ e₁ K) := by
  refine ⟨?_, ?_, precWellFormed_nil 2, fun _ a _ h _ => absurd h.1 (not_transGen_nil _ a),
    fun _ a _ h _ => absurd h.1 (not_transGen_nil a _)⟩
  · refine ⟨rfl, by simp, by simp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro job (rfl | rfl) o ho M hM <;> simp at ho <;> subst ho <;> simp at hM <;> subst hM <;>
      omega
  · simp

/-- On machines `1` and `2` both jobs run at `0`: completion times `1 + 1`. -/
private theorem parallel_feasible :
    MultipurposeParallelPrecedenceTotalCompletionFeasible (two 1 2 2) :=
  ⟨fun t => t.1 + 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩

/-- The operation of job `0` in `two 1 1 2`. -/
private abbrev op0 : Operation (two 1 1 2).1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The operation of job `1` in `two 1 1 2`. -/
private abbrev op1 : Operation (two 1 1 2).1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Both jobs need machine `1`, so one starts at `1` or later and the completion times sum to
`3` or more. -/
private theorem shared_infeasible :
    ¬ MultipurposeParallelPrecedenceTotalCompletionFeasible (two 1 1 2) := by
  rintro ⟨a, σ, ⟨ha, hd, -⟩, -, hs⟩
  have hl : ∀ t, opLength (two 1 1 2).1 t = 1 := by unfold opLength; decide
  have a0 : a op0 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op0
  have a1 : a op1 = 1 := by simpa [MultiPurposeJobShopThreeJobs.eligible] using ha op1
  have h := hd op0 op1 (by decide) (a0.trans a1.symm) (by rw [hl]; decide) (by rw [hl]; decide)
  have hsum := (Finset.sum_le_sum_of_subset (f := fun t => σ t + opLength (two 1 1 2).1 t)
    (Finset.subset_univ {op0, op1})).trans hs
  rw [Finset.sum_pair (by decide)] at hsum
  rw [hl, hl] at h
  simp only [hl] at hsum
  change _ ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of `two 1 2 2`. -/
example : multipurposeParallelTwoMachinesChainsTotalCompletionDec (bitEncode (two 1 2 2)) =
    true := by
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
    two_wellFormed 1 2 2 (by decide) (by decide), parallel_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 1 2`. -/
example : WellFormed (two 1 1 2) ∧
    multipurposeParallelTwoMachinesChainsTotalCompletionDec (bitEncode (two 1 1 2)) = false :=
  ⟨two_wellFormed 1 1 2 (by decide) (by decide), by
    simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, bitDecode_bitEncode,
      shared_infeasible]⟩

/-- Malformed: machine `3` of two. The feasibility predicate does not read the machine count and
accepts the instance. -/
example : MultipurposeParallelPrecedenceTotalCompletionFeasible (two 1 3 2) ∧
    ¬ WellFormed (two 1 3 2) := by
  refine ⟨⟨fun t => 2 * t.1 + 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.1 ?_⟩
  unfold MPMWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesChainsTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesChainsMakespanInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
