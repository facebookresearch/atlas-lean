/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionChainsUnitSerialBatchingWeightedCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# NP verifier tests for unit-time serial batching with chain precedence

A two-job chain meets the bound with two separate batches. Its encoding is accepted by
the verifier from NP membership, while an insufficient bound, a missing weight, and a
truncated encoding are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ChainsUnitSerialBatchingWeightedCompletionChainsUnitSerialBatchingWeightedCompletionMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.ChainsSerialBatchingCompletionTime
  (Job Prec completionTime)

private abbrev chain (bound : ℕ) (ws : List ℕ := [5, 1]) :
    ChainsUnitSerialBatchingWeightedCompletionInstance :=
  (([1, 1], [(0, 1)], 1, bound), ws)

private theorem chainWellFormed : WellFormed (chain 14) := by
  refine ⟨⟨by decide, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩, by decide, by decide⟩
  · unfold Prec
    decide
  · unfold Prec
    decide
  · unfold ChainsSerialBatchingCompletionTime.ImmediatePredecessor Prec
    decide
  · unfold ChainsSerialBatchingCompletionTime.ImmediatePredecessor Prec
    decide

private theorem acceptsSplit :
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 14)) = true := by
  have feasible : ChainsUnitSerialBatchingWeightedCompletionFeasible (chain 14) := by
    refine ⟨fun j => j.val, ?_, by decide⟩
    unfold Prec
    decide
  simp [chainsUnitSerialBatchingWeightedCompletionDec, chainWellFormed, feasible]

private theorem rejectsTightBound :
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 11)) = false := by
  rw [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨_, β, _, hsum⟩
  have lower (j : Job (chain 11).1) : 2 ≤ completionTime (chain 11).1 β j := by
    have hbatch : 1 ≤ ((Finset.univ.image β).filter fun b => b ≤ β j).card :=
      Finset.card_pos.mpr ⟨β j, by simp⟩
    have hjob : 1 ≤ ∑ k ∈ Finset.univ.filter (fun k => β k ≤ β j),
        ChainsSerialBatchingCompletionTime.processingTime (chain 11).1 k := by
      have hunit : ∀ k : Job (chain 11).1,
          ChainsSerialBatchingCompletionTime.processingTime (chain 11).1 k = 1 := by decide
      rw [← hunit j]
      exact Finset.single_le_sum
        (f := ChainsSerialBatchingCompletionTime.processingTime (chain 11).1)
        (fun _ _ => Nat.zero_le _) (by simp :
          j ∈ Finset.univ.filter (fun k => β k ≤ β j))
    change 2 ≤ 1 * _ + _
    omega
  have h₀ := lower 0
  have h₁ := lower 1
  change ∑ j : Fin 2, weight (chain 11) j * completionTime (chain 11).1 β j ≤ 11 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 5 * completionTime _ β 0 + 1 * completionTime _ β 1 ≤ 11 at hsum
  omega

private theorem rejectsMissingWeight :
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (chain 14 [5])) = false := by
  have h : ¬ WellFormed (chain 14 [5]) := fun hw => by
    have hh := hw.2.2
    simp at hh
  simp [chainsUnitSerialBatchingWeightedCompletionDec, h]

private theorem rejectsTruncated : chainsUnitSerialBatchingWeightedCompletionDec [true] = false :=
  rfl

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 14)).length ∧
      R (bitEncode (chain 14), w) = true) ∧
    ∀ x ∈ [bitEncode (chain 11), bitEncode (chain 14 [5]), [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, h⟩ := chainsUnitSerialBatchingWeightedCompletion_mem_NP
  refine ⟨p, R, hp, (h _).mp acceptsSplit, ?_⟩
  intro x hx w hw
  have rejected : chainsUnitSerialBatchingWeightedCompletionDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact rejectsTightBound
    · exact rejectsMissingWeight
    · exact rejectsTruncated
  exact Bool.eq_false_iff.mpr fun hR => Bool.false_ne_true (rejected ▸ (h x).mpr ⟨w, hw, hR⟩)

end ChainsUnitSerialBatchingWeightedCompletionChainsUnitSerialBatchingWeightedCompletionMemNP
end CSLibExtTest.Complexity.NPComplete
