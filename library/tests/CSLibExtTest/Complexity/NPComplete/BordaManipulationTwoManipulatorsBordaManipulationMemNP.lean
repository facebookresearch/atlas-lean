/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsBordaManipulationMemNP
import Mathlib.Data.List.Permutation

/-!
# Tests for Borda manipulation with two manipulators

The same polynomial-time verifier must accept bounded certificates for both positive
instances and reject every bounded certificate for each negative instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)

private def input (i : BordaManipulationInstance) := bitEncode i

private def accepts (p : Polynomial ℕ) (r : List Bool × List Bool → Bool) (x : List Bool) :=
  ∃ w : List Bool, w.length ≤ p.eval x.length ∧ r (x, w) = true

example : ∃ (p : Polynomial ℕ) (r : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime r ∧
    accepts p r (input (3, [[1, 0, 2], [2, 0, 1]], 0)) ∧
    accepts p r (input (3, [], 2)) ∧
    ¬ accepts p r (input (2, [[1, 0], [1, 0], [1, 0]], 0)) ∧
    ¬ accepts p r (input (3, [[0, 1, 1]], 0)) ∧
    ¬ accepts p r (input (3, [], 3)) ∧
    ¬ accepts p r [true] := by
  obtain ⟨p, r, hr, h⟩ := bordaManipulation_mem_NP
  have spec (x : List Bool) : accepts p r x ↔ bordaManipulationDec x = true := (h x).symm
  refine ⟨p, r, hr, ?_⟩
  simp only [spec, input, bordaManipulationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold WellFormed IsVote
    decide
  · refine ⟨[0, 1, 2], [0, 2, 1], ?_, ?_, ?_⟩ <;> (try unfold IsVote) <;> decide
  · unfold WellFormed IsVote
    decide
  · refine ⟨[2, 1, 0], [2, 0, 1], ?_, ?_, ?_⟩ <;> (try unfold IsVote) <;> decide
  · rintro ⟨_, a, b, ha, hb, hw⟩
    have impossible : ∀ a ∈ (List.range 2).permutations', ∀ b ∈ (List.range 2).permutations',
        bordaScore 2 ([[1, 0], [1, 0], [1, 0]] ++ [a, b]) 0 <
          bordaScore 2 ([[1, 0], [1, 0], [1, 0]] ++ [a, b]) 1 := by decide
    exact (impossible a (List.mem_permutations'.mpr ha) b
      (List.mem_permutations'.mpr hb)).not_ge (hw 1 (by decide))
  · exact fun h => (by unfold WellFormed IsVote; decide :
      ¬ WellFormed (3, [[0, 1, 1]], 0)) h.1
  · exact fun h => (by decide : ¬ (3 : ℕ) < 3) h.1.2
  · have ht : bitDecode (α := BordaManipulationInstance) [true] = none := rfl
    simp [ht]

end MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
