/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersMemNP

/-!
# MAXIMUM COMPATIBLE CHARACTER SET for binary characters: NP membership tests

Four species and three characters: the first two show all four gametes, and the third shows at
most three gametes against each of them. So at most two of the characters are pairwise
compatible: the instance is accepted with bound two and rejected with bound three. The verifier
that NP membership provides accepts a short certificate for the first instance and no short
certificate for the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumCompatibleBinaryCharactersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharacters
open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)

-- The three columns, one state per species.
private abbrev trioColumns : List (List Bool) :=
  [[false, false, true, true], [false, true, false, true], [false, false, false, true]]

-- At least two pairwise compatible characters.
private abbrev pairBound : MaximumCompatibleBinaryCharactersInstance := (4, trioColumns, 2)

-- Three pairwise compatible characters.
private abbrev trioBound : MaximumCompatibleBinaryCharactersInstance := (4, trioColumns, 3)

-- The first two characters show all four gametes, at the species `0`, `1`, `2` and `3`.
example :
    FourGametes (character pairBound ⟨0, by decide⟩) (character pairBound ⟨1, by decide⟩) := by
  rintro (_ | _) (_ | _)
  exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩]

private theorem pairBound_accepted :
    maximumCompatibleBinaryCharactersDec (bitEncode pairBound) = true := by
  have hw : WellFormed pairBound := by unfold WellFormed; decide
  have hf : MaximumCompatibleBinaryCharactersFeasible pairBound := by
    unfold MaximumCompatibleBinaryCharactersFeasible FourGametes
    decide
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, hw, hf]

private theorem trioBound_rejected :
    maximumCompatibleBinaryCharactersDec (bitEncode trioBound) = false := by
  have hf : ¬ MaximumCompatibleBinaryCharactersFeasible trioBound := by
    unfold MaximumCompatibleBinaryCharactersFeasible FourGametes
    decide
  simp [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, hf]

-- The verifier accepts a certificate of polynomial length for the accepted instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode pairBound).length ∧ R (bitEncode pairBound, w) = true := by
  obtain ⟨p, R, hR, h⟩ := maximumCompatibleBinaryCharacters_mem_NP
  exact ⟨p, R, hR, (h _).mp pairBound_accepted⟩

-- The verifier accepts no certificate of polynomial length for the rejected instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode trioBound).length → R (bitEncode trioBound, w) = false := by
  obtain ⟨p, R, hR, h⟩ := maximumCompatibleBinaryCharacters_mem_NP
  refine ⟨p, R, hR, fun w hw => Bool.eq_false_iff.mpr fun hr => ?_⟩
  simpa [trioBound_rejected] using (h _).mpr ⟨w, hw, hr⟩

end CSLibExtTest.Complexity.NPComplete.MaximumCompatibleBinaryCharactersMemNP
