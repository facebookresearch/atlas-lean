/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesHardness

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- In the field with four elements, `α * α = 1 + α` and `α * (1 + α) = 1`.
example : mul 1 [0, 1] [false, true] [false, true] = [true, true] := by decide
example : mul 1 [0, 1] [false, true] [true, true] = [true, false] := by decide

-- Modulo `X ^ 6 + X ^ 3 + 1`, one listed set gives three points. The first two have the same
-- target value, so a constant codeword is within distance `1`.
example : decodingInstance 1 3 [[0, 1, 2]] =
    ([true, false, false, true, false, false, true],
      [[true, true, true, true, false, false], [false, false, false, true, false, false],
        [false, false, false, false, true, false]], 1,
      [[true, false, false, false, true, true], [true, false, false, false, true, true],
        [true, false, true, true, true, false]], 1) := by
  decide

/-- The decision of the reduced string of an encoded instance. -/
private theorem dec_reduce_encode (x : ℕ × List (List ℕ)) :
    maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce (bitEncode x)) = true ↔
      ExactCoverBy3Sets.WellFormed x ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible x := by
  rw [← dec_reduce]
  simp [ExactCoverBy3Sets.exactCoverBy3SetsDec, bitDecode_bitEncode]

-- The empty universe has the empty cover.
example : maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce (bitEncode
    ((0, []) : ℕ × List (List ℕ)))) = true :=
  (dec_reduce_encode _).mpr ⟨by simp [ExactCoverBy3Sets.WellFormed], [], by simp, by simp⟩

-- The same set listed twice, in two orders.
example : maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce (bitEncode
    ((1, [[0, 1, 2], [2, 0, 1]]) : ℕ × List (List ℕ)))) = true := by
  refine (dec_reduce_encode _).mpr ⟨by simp [ExactCoverBy3Sets.WellFormed], [[0, 1, 2]],
    by decide, fun u hu => ⟨[0, 1, 2], ?_, by simp⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, true_and]
  omega

-- Fewer listed sets than a cover needs.
example : maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce (bitEncode
    ((2, [[0, 1, 2]]) : ℕ × List (List ℕ)))) = false := by
  rw [← Bool.not_eq_true, dec_reduce_encode]
  rintro ⟨-, sub, hsub, h⟩
  obtain ⟨s, ⟨hs, h3⟩, -⟩ := h 3 (by decide)
  rw [List.mem_singleton.mp (hsub.subset hs)] at h3
  simp at h3

-- Malformed: a listed set repeats an element.
example : maximumLikelihoodDecodingOfReedSolomonCodesDec (reduce (bitEncode
    ((1, [[0, 1, 2], [0, 0, 1]]) : ℕ × List (List ℕ)))) = false := by
  rw [← Bool.not_eq_true, dec_reduce_encode]
  exact fun h => by simpa using (h.1 [0, 0, 1] (by simp)).2.1

-- A truncated string goes to a malformed instance.
example : reduce [true] = bitEncode
    (([], [], 0, [], 0) : MaximumLikelihoodDecodingOfReedSolomonCodesInstance) := by
  decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maximumLikelihoodDecodingOfReedSolomonCodesDec
      (f (encodeCNF [[(2, true), (3, false)], [(2, false)]])) = true ∧
    maximumLikelihoodDecodingOfReedSolomonCodesDec
      (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    maximumLikelihoodDecodingOfReedSolomonCodesDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maximumLikelihoodDecodingOfReedSolomonCodes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesHardness
