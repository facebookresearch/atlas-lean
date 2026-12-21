/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeParallelPrecedenceTotalCompletionInstance) :
    multipurposeParallelPrecedenceTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  simp [multipurposeParallelPrecedenceTotalCompletionDec, bitDecode_bitEncode]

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

/-- Pairs that all go from a smaller to a larger job give no precedence cycle. -/
private theorem precWellFormed_of_increasing (n : ℕ) (A : List (ℕ × ℕ))
    (hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n) (h : ∀ a ∈ A, a.1 < a.2) : PrecWellFormed n A := by
  refine ⟨hA, fun j hj => ?_⟩
  have key : ∀ a b : Fin n, Relation.TransGen (Prec A) a b → (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key j j hj)

/-- One machine `1`, two unit jobs `0 → 1`, and the bound `K`. -/
private abbrev chain (K : ℕ) : MultipurposeParallelPrecedenceTotalCompletionInstance :=
  ((1, [[(1, [1])], [(1, [1])]], K), [(0, 1)])

/-- `chain K` is well formed. -/
private theorem chain_wellFormed (K : ℕ) : WellFormed (chain K) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [chain, MPMWellFormed]
  · decide
  · decide
  · decide
  · exact precWellFormed_of_increasing 2 _ (by decide) (by decide)

/-- Job `0` at `0` and job `1` at `1`: completion times `1 + 2 = 3`. -/
private theorem chain_three_feasible :
    MultipurposeParallelPrecedenceTotalCompletionFeasible (chain 3) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    unfold Prec opLength; decide, by unfold opLength; decide⟩

/-- The operation of job `0` in `chain 2`. -/
private abbrev op0 : Operation (chain 2).1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩

/-- The operation of job `1` in `chain 2`. -/
private abbrev op1 : Operation (chain 2).1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Job `1` waits for job `0`, so the completion times sum to `1 + 2` or more. -/
private theorem chain_two_infeasible :
    ¬ MultipurposeParallelPrecedenceTotalCompletionFeasible (chain 2) := by
  rintro ⟨a, σ, -, hprec, hs⟩
  have hl : ∀ t, opLength (chain 2).1 t = 1 := by unfold opLength; decide
  have hp := hprec op0 op1 (by simp [Prec])
  have hsum := (Finset.sum_le_sum_of_subset (f := fun t => σ t + opLength (chain 2).1 t)
    (Finset.subset_univ {op0, op1})).trans hs
  rw [Finset.sum_pair (by decide)] at hsum
  rw [hl] at hp
  simp only [hl] at hsum
  change _ ≤ 2 at hsum
  omega

/-- The decision problem accepts the encoding of `chain 3`. -/
example : multipurposeParallelPrecedenceTotalCompletionDec (bitEncode (chain 3)) = true := by
  simp [multipurposeParallelPrecedenceTotalCompletionDec, bitDecode_bitEncode, chain_wellFormed,
    chain_three_feasible]

/-- It rejects the encoding of the well-formed instance `chain 2`. -/
example : WellFormed (chain 2) ∧
    multipurposeParallelPrecedenceTotalCompletionDec (bitEncode (chain 2)) = false :=
  ⟨chain_wellFormed 2, by
    simp [multipurposeParallelPrecedenceTotalCompletionDec, bitDecode_bitEncode,
      chain_two_infeasible]⟩

/-- Malformed: a job of length `2`. The feasibility predicate alone accepts the instance. -/
example : MultipurposeParallelPrecedenceTotalCompletionFeasible ((1, [[(2, [1])]], 2), []) ∧
    ¬ WellFormed (((1, [[(2, [1])]], 2), []) :
      MultipurposeParallelPrecedenceTotalCompletionInstance) := by
  refine ⟨⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide, by
    simp [Prec], by unfold opLength; decide⟩, fun h => absurd h.2.2.1 (by decide)⟩

/-- Malformed: no machines. -/
example : ¬ WellFormed (((0, [], 0), []) : MultipurposeParallelPrecedenceTotalCompletionInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelPrecedenceTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelPrecedenceTotalCompletionInstance) [true] =
      none := rfl
  simp [multipurposeParallelPrecedenceTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
