/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests of the reduction from SAT to `1|chains; pⱼ = 1; s-batch|∑ wⱼCⱼ`
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example : NPHard chainsUnitSerialBatchingWeightedCompletionDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_chainsUnitSerialBatchingWeightedCompletion

-- One map answers a satisfiable formula, two opposite unit clauses and a truncated input.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    chainsUnitSerialBatchingWeightedCompletionDec
      (f (encodeCNF [[(2, true), (3, false)], [(2, false)]])) = true ∧
    chainsUnitSerialBatchingWeightedCompletionDec
      (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    chainsUnitSerialBatchingWeightedCompletionDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chainsUnitSerialBatchingWeightedCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

-- Two chains of two unit jobs, with weighted parts of lengths `1` and `2`.
example : gadget 2 2 1 1 (fun c => c + 1) =
    (([1, 1, 1, 1], [(0, 1), (2, 3)], 24, 1152), [1, 0, 0, 2]) := by
  decide

-- The budget for the set-up time `24` is the cost of batches of sizes `48` and `24`.
example : budget 1 2 = 48 * (24 + 48) + 24 * (24 + 24 + 48 + 24) := rfl

-- Chains with weighted parts of lengths `48` and `24` meet that budget.
example : ChainsUnitSerialBatchingWeightedCompletionFeasible
    (gadget 2 48 1 2 fun c => if c = 0 then 48 else 24) :=
  (gadget_feasible_iff (by decide) (by decide)).2 ⟨id, by decide⟩

-- Two chains with weighted parts of length `36` do not.
example : ¬ ChainsUnitSerialBatchingWeightedCompletionFeasible (gadget 2 48 1 2 fun _ => 36) := by
  rw [gadget_feasible_iff (by decide) (by decide)]
  unfold Fills
  decide

-- A well-formed list of triples, a repeated entry, an entry out of range, a short triple, and
-- fewer triples than an exact cover needs.
example : faults (1, [[0, 1, 2], [2, 0, 1]]) = 0 ∧ faults (1, [[0, 1, 1]]) = 1 ∧
    faults (1, [[0, 1, 3]]) = 1 ∧ faults (1, [[0, 1]]) = 1 ∧ faults (2, [[0, 1, 2]]) = 1 := by
  decide

private theorem dec_reduce (a : ExactCoverBy3Sets.ExactCoverBy3SetsInstance) :
    chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (reduce a)) = true ↔
      ExactCoverBy3Sets.WellFormed a ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible a := by
  rw [← reduce_iff]
  simp [chainsUnitSerialBatchingWeightedCompletionDec, bitDecode_bitEncode]

-- An exact cover exists, and the image is accepted.
example : chainsUnitSerialBatchingWeightedCompletionDec (bitEncode (reduce (1, [[0, 1, 2]]))) =
    true :=
  (dec_reduce _).2 ⟨by simp [ExactCoverBy3Sets.WellFormed],
    [[0, 1, 2]], List.Sublist.refl _, fun x hx => ⟨[0, 1, 2], by simp; omega, by simp⟩⟩

-- No exact cover exists, since no triple contains `5`, and the image is rejected.
example : chainsUnitSerialBatchingWeightedCompletionDec
    (bitEncode (reduce (2, [[0, 1, 2], [2, 3, 4]]))) = false := by
  rw [← Bool.not_eq_true, dec_reduce]
  rintro ⟨-, sub, hsub, h⟩
  obtain ⟨s, ⟨hs, h5⟩, -⟩ := h 5 (by decide)
  have := hsub.subset hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> simp at h5

-- A malformed list of triples goes to a malformed instance.
example : ¬ WellFormed (reduce (1, [[0, 1, 1]])) := fun h =>
  absurd (h.2.1 0 (by decide)) (by decide)

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
