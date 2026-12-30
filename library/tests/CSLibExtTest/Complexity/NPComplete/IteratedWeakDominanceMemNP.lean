/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IteratedWeakDominanceMemNP

/-!
# IWD-STRATEGY-ELIMINATION NP membership tests

The tests decide a game in which the distinguished column strategy is eliminated only after a row
strategy, and a malformed instance, and they extract the verifier that NP membership provides.

The test of the extracted verifier is adapted from that of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the test of the malformed
instance follows the one in `CSLibExtTest.Complexity.NPComplete.IteratedWeakDominanceDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.IteratedWeakDominanceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IteratedWeakDominance

-- Two rows and two columns. Row `0` beats row `1` for the row player against both columns. The
-- column player prefers column `0` against row `0` and column `1` against row `1`, so column `1`
-- is weakly dominated only once row `1` is gone. The distinguished strategy is column `1`.
private abbrev twoStep : IteratedWeakDominanceInstance :=
  (2, 2, [[((1, 0), (1, 0)), ((1, 0), (0, 0))], [((0, 0), (0, 0)), ((0, 0), (1, 0))]], true, 1)

private theorem twoStep_accepted : iteratedWeakDominanceDec (bitEncode twoStep) = true := by
  simp only [iteratedWeakDominanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (Finset.univ.erase 1, Finset.univ.erase 1), ?_, ?_⟩
  · refine Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := (Finset.univ.erase 1, Finset.univ)) ?_) ?_
    · refine Or.inl ⟨1, Finset.mem_univ _, ⟨0, Finset.mem_univ _, ?_, 0, Finset.mem_univ _, ?_⟩,
        rfl⟩
      · unfold rowUtility entry; decide
      · unfold rowUtility entry; decide
    · refine Or.inr ⟨1, Finset.mem_univ _, ⟨0, Finset.mem_univ _, ?_, 0, by decide, ?_⟩, rfl⟩
      · unfold colUtility entry; decide
      · unfold colUtility entry; decide
  · show ∀ c ∈ (Finset.univ.erase 1 : Finset (Fin 2)), (c : ℕ) ≠ 1
    decide

-- A distinguished column index past the last column is malformed.
private abbrev badTarget : IteratedWeakDominanceInstance := (1, 1, [[((0, 0), (0, 0))]], true, 1)

private theorem badTarget_rejected : iteratedWeakDominanceDec (bitEncode badTarget) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [iteratedWeakDominanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  exact absurd h (by decide)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoStep).length ∧
      R (bitEncode twoStep, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode badTarget).length →
      R (bitEncode badTarget, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := iteratedWeakDominance_mem_NP
  refine ⟨p, R, hR, (h _).mp twoStep_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode badTarget, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [badTarget_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.IteratedWeakDominanceMemNP
