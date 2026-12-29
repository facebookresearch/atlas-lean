/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityMemNP
import Mathlib.Data.Fin.VecNotation

/-! # MASTERMIND SATISFIABILITY belongs to NP: instances

A yes-instance with two colors and two positions, a well-formed instance that no code satisfies,
two malformed instances (one color only; a repeated guess), and the axioms of the theorem. -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)

-- The guess `[0, 1]` with no black and two white pegs: the code `[1, 0]` swaps its two colors.
example : mastermindSatisfiabilityDec
    (bitEncode ((2, 2, [([0, 1], 0, 2)]) : MastermindSatisfiabilityInstance)) = true := by
  simp only [mastermindSatisfiabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, ![1, 0], by decide⟩

-- The guess `[0, 1]` with one black and one white peg: on two positions, the position that is not
-- black has the other color in the guess and in the code, so it is black too or no match at all.
-- Every code of two colors fails, although the instance is well formed.
example : WellFormed ((2, 2, [([0, 1], 1, 1)]) : MastermindSatisfiabilityInstance) := by
  unfold WellFormed
  decide

example : mastermindSatisfiabilityDec
    (bitEncode ((2, 2, [([0, 1], 1, 1)]) : MastermindSatisfiabilityInstance)) = false := by
  simp only [mastermindSatisfiabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, s, hs⟩
  revert s
  decide

-- A single color is not a game: `1 < κ` fails, whatever the guesses.
example : mastermindSatisfiabilityDec
    (bitEncode ((1, 1, [([0], 1, 0)]) : MastermindSatisfiabilityInstance)) = false := by
  simp only [mastermindSatisfiabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨hκ, -⟩, -⟩
  omega

-- The same scored guess twice is malformed, although the code `[0]` scores both copies.
example : mastermindSatisfiabilityDec
    (bitEncode ((2, 1, [([0], 1, 0), ([0], 1, 0)]) : MastermindSatisfiabilityInstance)) =
      false := by
  simp only [mastermindSatisfiabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, hnd, -⟩, -⟩
  simp at hnd

#print axioms mastermindSatisfiability_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

end
