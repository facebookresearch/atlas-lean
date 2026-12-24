/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCardinalitySMTIMemNP

/-!
# MAX CARDINALITY SMTI NP membership tests

The tests decide an instance of two men and two women with the same strict preferences, whose
stable matching pairs each man with the woman of his index, a bound `K` above the number of pairs
of any matching, a list naming one woman twice, `K = 0` and an undecodable bit string, and they
extract the verifier that NP membership provides.

The `[true]` test and the test that extracts the verifier follow the last two tests of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the `[true]` and
double-listing tests repeat tests of `CSLibExtTest.Complexity.NPComplete.MaxCardinalitySMTIDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxCardinalitySMTIMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCardinalitySMTI

private instance (L : List (List ℕ)) (p : ℕ) : Decidable (Acceptable L p) := by
  unfold Acceptable; infer_instance

private instance (L : List (List ℕ)) (p p' : ℕ) : Decidable (StrictlyPrefers L p p') := by
  unfold StrictlyPrefers; infer_instance

-- Both men rank woman `0` before woman `1`, and both women rank man `0` before man `1`: the
-- matching of man `0` with woman `0` and man `1` with woman `1` is stable and has two pairs.
private def sameOrder : MaxCardinalitySMTIInstance :=
  (2, [[[0], [1]], [[0], [1]]], [[[0], [1]], [[0], [1]]], 2)

private theorem sameOrder_accepted : maxCardinalitySMTIDec (bitEncode sameOrder) = true := by
  simp only [maxCardinalitySMTIDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed sameOrder; decide,
    {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩)}, ?_, ?_, by rfl⟩
  · refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun p hp q hq h => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
  · show ∀ m w : Fin 2, ¬ Blocks (2, [[[0], [1]], [[0], [1]]], [[[0], [1]], [[0], [1]]], 2)
      ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) m w
    unfold Blocks
    decide

-- One man and one woman who list each other: no matching has two pairs.
private def onePair : MaxCardinalitySMTIInstance := (1, [[[0]]], [[[0]]], 2)

private theorem onePair_rejected : maxCardinalitySMTIDec (bitEncode onePair) = false := by
  simp only [maxCardinalitySMTIDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, M, -, -, hK⟩
  have h1 : Fintype.card (Fin onePair.1 × Fin onePair.1) = 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rfl
  have := Finset.card_le_univ M
  change 2 ≤ M.card at hK
  omega

-- A list naming woman `0` twice is malformed.
example : maxCardinalitySMTIDec
    (bitEncode ((1, [[[0], [0]]], [[[0]]], 1) : MaxCardinalitySMTIInstance)) = false := by
  simp only [maxCardinalitySMTIDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

-- The bound `K` must be positive.
example : maxCardinalitySMTIDec
    (bitEncode ((1, [[[0]]], [[[0]]], 0) : MaxCardinalitySMTIInstance)) = false := by
  simp only [maxCardinalitySMTIDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed; decide)

example : maxCardinalitySMTIDec [true] = false := by
  have hd : bitDecode (α := MaxCardinalitySMTIInstance) [true] = none := rfl
  simp [maxCardinalitySMTIDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sameOrder).length ∧
      R (bitEncode sameOrder, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode onePair).length →
      R (bitEncode onePair, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maxCardinalitySMTI_mem_NP
  refine ⟨p, R, hR, (h _).mp sameOrder_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode onePair, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [onePair_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaxCardinalitySMTIMemNP
