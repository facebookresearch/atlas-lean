/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegMemNP

/-!
# Tests for black-peg Mastermind membership
-/

namespace CSLibExtTest.Complexity.NPComplete.MastermindSatisfiabilityBlackPegMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
open MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability (blackPegs)

-- With no guesses the verifier must still distinguish an empty alphabet from an empty code.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ k n : ℕ,
      let x := bitEncode ((k, n, []) : MastermindSatisfiabilityBlackPegInstance)
      (∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ↔ n = 0 ∨ 0 < k := by
  obtain ⟨p, R, hp, h⟩ := mastermindSatisfiabilityBlackPeg_mem_NP
  refine ⟨p, R, hp, fun k n => ?_⟩
  dsimp only
  rw [← h]
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, v, -⟩
    by_cases hn : n = 0
    · exact .inl hn
    · exact .inr (Nat.zero_lt_of_lt (v ⟨0, Nat.pos_of_ne_zero hn⟩).isLt)
  · rintro (rfl | hk)
    · exact ⟨by simp [WellFormed], Fin.elim0, by simp⟩
    · exact ⟨by simp [WellFormed], fun _ => ⟨0, hk⟩, by simp⟩

-- Against the code (0, 1), the first guess matches once and the second matches nowhere.
example : mastermindSatisfiabilityBlackPegDec (bitEncode
    ((2, 2, [([0, 0], 1), ([1, 0], 0)]) : MastermindSatisfiabilityBlackPegInstance)) = true := by
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, fun j => j, by unfold blackPegs; decide⟩

-- Two different scores for the same guess cannot come from one hidden code.
example : mastermindSatisfiabilityBlackPegDec (bitEncode
    ((2, 1, [([1], 0), ([1], 1)]) : MastermindSatisfiabilityBlackPegInstance)) = false := by
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, v, h⟩
  have h₀ := h ([1], 0) (by simp)
  have h₁ := h ([1], 1) (by simp)
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

end CSLibExtTest.Complexity.NPComplete.MastermindSatisfiabilityBlackPegMemNP
