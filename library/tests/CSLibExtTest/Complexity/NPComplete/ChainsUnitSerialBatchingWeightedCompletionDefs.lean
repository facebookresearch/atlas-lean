/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

open ChainsSerialBatchingCompletionTime (ChainsSerialBatchingCompletionTimeInstance Job Prec
  completionTime processingTime ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two unit jobs, the chain `0 → 1`, set-up time `1`, bound `K`, and the weights `w`. -/
private abbrev chain (K : ℕ) (w : List ℕ) : ChainsUnitSerialBatchingWeightedCompletionInstance :=
  (([1, 1], [(0, 1)], 1, K), w)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : ChainsUnitSerialBatchingWeightedCompletionInstance) :
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible i := by
  simp [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode]

/-- A missing weight reads as `0` (`List.getD`). -/
example : weight (chain 6 [5]) ⟨1, by decide⟩ = 0 ∧ weight (chain 6 [5]) ⟨0, by decide⟩ = 5 :=
  ⟨rfl, rfl⟩

/-- The chain with unit weights is well formed. -/
private theorem chain_wellFormed (K : ℕ) (hK : K = 6 ∨ K = 4) :
    WellFormed (chain K [1, 1]) := by
  rcases hK with rfl | rfl <;>
  · refine ⟨⟨by decide, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩, by decide, by decide⟩
    · unfold Prec; decide
    · unfold Prec; decide
    · unfold ImmediatePredecessor Prec; decide
    · unfold ImmediatePredecessor Prec; decide

/-- Every batching completes each job at its batch's set-up plus its own processing time or
later. -/
private theorem le_completionTime (K : ℕ) (β : Job (chain K [1, 1]).1 → ℕ)
    (j : Job (chain K [1, 1]).1) : 1 + 1 ≤ completionTime (chain K [1, 1]).1 β j := by
  unfold completionTime
  have hc : 1 ≤ ((Finset.univ.image β).filter fun b => b ≤ β j).card :=
    Finset.card_pos.mpr ⟨β j, by simp⟩
  have hs : processingTime (chain K [1, 1]).1 j ≤
      ∑ j' ∈ Finset.univ.filter (fun j' => β j' ≤ β j), processingTime (chain K [1, 1]).1 j' :=
    Finset.single_le_sum (f := processingTime (chain K [1, 1]).1) (fun _ _ => Nat.zero_le _)
      (by simp)
  have hp : processingTime (chain K [1, 1]).1 j = 1 := by
    unfold processingTime; fin_cases j <;> rfl
  change 1 * _ + _ ≥ 2
  omega

/-- A job in the last batch waits for both processing times. -/
private theorem three_le_completionTime (K : ℕ) (β : Job (chain K [1, 1]).1 → ℕ)
    (j : Job (chain K [1, 1]).1) (h : ∀ j', β j' ≤ β j) :
    1 + 2 ≤ completionTime (chain K [1, 1]).1 β j := by
  unfold completionTime
  have hc : 1 ≤ ((Finset.univ.image β).filter fun b => b ≤ β j).card :=
    Finset.card_pos.mpr ⟨β j, by simp⟩
  rw [Finset.filter_true_of_mem fun j' _ => h j']
  have hsum : ∑ j' : Job (chain K [1, 1]).1, processingTime (chain K [1, 1]).1 j' = 2 := by
    change ∑ j' : Fin 2, processingTime (chain K [1, 1]).1 j' = 2
    rw [Fin.sum_univ_two]; rfl
  change 1 * _ + ∑ j' : Job (chain K [1, 1]).1, processingTime (chain K [1, 1]).1 j' ≥ 3
  omega

/-- One shared batch: both jobs complete at `3`, weighted total `6`. -/
private theorem chain_six_feasible :
    ChainsUnitSerialBatchingWeightedCompletionFeasible (chain 6 [1, 1]) :=
  ⟨fun _ => 0, by unfold Prec; decide, by decide⟩

/-- Each job completes at `2` or later and the one in the later batch at `3` or later, so the
weighted total is at least `5`. -/
private theorem chain_four_infeasible :
    ¬ ChainsUnitSerialBatchingWeightedCompletionFeasible (chain 4 [1, 1]) := by
  rintro ⟨β, -, hsum⟩
  change ∑ j : Fin 2, weight (chain 4 [1, 1]) j * completionTime (chain 4 [1, 1]).1 β j ≤ 4
    at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * _ + 1 * _ ≤ 4 at hsum
  have a := le_completionTime 4 β 0
  have b := le_completionTime 4 β 1
  rcases le_total (β 0) (β 1) with h | h
  · have := three_le_completionTime 4 β 1 fun j' => by fin_cases j' <;> simp [h]
    omega
  · have := three_le_completionTime 4 β 0 fun j' => by fin_cases j' <;> simp [h]
    omega

/-- Weights change the objective: with weights `3` and `0` the job of weight `3` alone in the
first batch completes at `2`, total `6`. -/
example : ∑ j : Fin 2, weight (chain 9 [3, 0]) j *
    completionTime (chain 9 [3, 0]).1 (fun j => j.1) j = 6 := by
  decide

/-- The decision problem accepts the encoding of `chain 6 [1, 1]`. -/
example : chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 6 [1, 1])) = true := by
  simp [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode,
    chain_wellFormed 6 (.inl rfl), chain_six_feasible]

/-- It rejects the encoding of the well-formed instance `chain 4 [1, 1]`. -/
example : WellFormed (chain 4 [1, 1]) ∧
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 4 [1, 1])) = false :=
  ⟨chain_wellFormed 4 (.inr rfl), by
    simp [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode,
      chain_four_infeasible]⟩

/-- Malformed but feasible: with no weights listed every job weighs `0`, so the bound `0` holds,
and the decision problem rejects the instance only through `WellFormed`. -/
example : ChainsUnitSerialBatchingWeightedCompletionFeasible (chain 0 []) ∧
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 0 [])) = false := by
  have hw : ¬ WellFormed (chain 0 []) := fun h => absurd h.2.2 (by decide)
  refine ⟨⟨fun _ => 0, by unfold Prec; decide, by decide⟩, ?_⟩
  simp [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: a processing time `2`, though the parent allows it. -/
example :
    ¬ WellFormed ((([2], [], 1, 5), [1]) : ChainsUnitSerialBatchingWeightedCompletionInstance) :=
  fun h => absurd (h.2.1 2 (by decide)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainsUnitSerialBatchingWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := ChainsUnitSerialBatchingWeightedCompletionInstance) [true] = none :=
    rfl
  simp [chainsUnitSerialBatchingWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
