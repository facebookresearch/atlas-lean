/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AdditionChainSequenceMemNP
import Mathlib.Tactic.FinCases

/-!
# ADDITION CHAIN FOR A SEQUENCE NP membership tests

The tests extract the verifier that NP membership provides. It accepts a short certificate for the
targets `2, 3` with bound `2`, and for the target `2` with bound `1` written with the
non-canonical payload `[false]`, and it rejects every short certificate for the target `4` with
bound `1`. The two instances with targets `2, 3` and `4`, and the proofs of their decisions, are
copied from the definition tests
`CSLibExtTest/Complexity/NPComplete/AdditionChainSequenceDefs.lean`, and the extraction of the
verifier follows the tests `CSLibExtTest/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
-/

namespace CSLibExtTest.Complexity.NPComplete.AdditionChainSequenceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence

-- The chain `1, 2, 3` of three terms contains the targets `2` and `3`.
private theorem two_three_accepted :
    additionChainSequenceDec (bitEncode (([2, 3], 2) : AdditionChainSequenceInstance)) = true := by
  have hw : WellFormed (([2, 3], 2) : AdditionChainSequenceInstance) := by
    unfold WellFormed; decide
  have hf : AdditionChainSequenceFeasible ([2, 3], 2) :=
    ⟨[1, 2, 3], by unfold IsAdditionChain; decide, le_rfl, by decide⟩
  simp [additionChainSequenceDec, bitDecode_bitEncode, hw, hf]

-- A chain of at most two terms is `1` or `1, 2`, so it misses the target `4`.
private theorem four_rejected :
    additionChainSequenceDec (bitEncode (([4], 1) : AdditionChainSequenceInstance)) = false := by
  have hf : ¬ AdditionChainSequenceFeasible (([4], 1) : AdditionChainSequenceInstance) := by
    rintro ⟨a, ⟨hh, -, hsum⟩, hlen, hmem⟩
    have h4 := hmem 4 (by simp)
    change a.length ≤ 2 at hlen
    match a, hh, hsum, hlen, h4 with
    | [b], hh, _, _, h4 => simp at hh h4; omega
    | [b, x], hh, hsum, _, h4 =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨j, k, hj, hk, he⟩ := hsum ⟨1, by simp⟩ (by simp)
      fin_cases j <;> fin_cases k <;> simp_all
  simp [additionChainSequenceDec, bitDecode_bitEncode, hf]

-- The target `2` with bound `1`, the target written as the payload `[false]` instead of the
-- canonical `[false, true]`.
private def twoRaw : List Bool := delimit (delimit [false]) ++ [true]

example : twoRaw ≠ bitEncode (([2], 1) : AdditionChainSequenceInstance) := by decide

-- The payload `[false]` has the value `2`, and the chain `1, 2` of two terms contains it.
private theorem twoRaw_accepted : additionChainSequenceDec twoRaw = true := by
  have hd : bitDecode (α := AdditionChainSequenceInstance) twoRaw = some ([2], 1) := rfl
  have hw : WellFormed (([2], 1) : AdditionChainSequenceInstance) := by
    unfold WellFormed; decide
  have hf : AdditionChainSequenceFeasible ([2], 1) :=
    ⟨[1, 2], by unfold IsAdditionChain; decide, le_rfl, by decide⟩
  simp [additionChainSequenceDec, hd, hw, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (([2, 3], 2) :
      AdditionChainSequenceInstance)).length ∧
      R (bitEncode (([2, 3], 2) : AdditionChainSequenceInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval twoRaw.length ∧ R (twoRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (([4], 1) :
      AdditionChainSequenceInstance)).length →
      R (bitEncode (([4], 1) : AdditionChainSequenceInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := additionChainSequence_mem_NP
  refine ⟨p, R, hR, (h _).mp two_three_accepted, (h _).mp twoRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (([4], 1) : AdditionChainSequenceInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [four_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.AdditionChainSequenceMemNP
