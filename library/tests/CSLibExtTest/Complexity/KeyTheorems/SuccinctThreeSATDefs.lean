/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete

open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding

/-- Bits are listed least significant first. -/
example : s3BitsOf 6 4 = [false, true, true, false] := by decide

example : s3BitsToNum [false, true, true, false] = 6 := rfl

/-- The empty list of gates is not a descriptor. -/
example (n : ℕ) : ¬ s3WellFormed [] n := fun h => absurd h.1 (by simp)

example (n : ℕ) : succinctThreeSatDec (bitEncode ((n, []) : ℕ × List S3Gate)) = false := by
  simp only [succinctThreeSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1.1 (by simp)

/-- A gate must not refer to itself, and an input gate must refer to one of the `n + 2` inputs. -/
example : ¬ s3ValidGate [(2, [0])] 0 0 := by simp [s3ValidGate]

example : ¬ s3ValidGate [(0, [2])] 0 0 := by simp [s3ValidGate]

/-- One clause over one variable whose three literals are positive: a satisfiable formula. -/
private def positive : List S3Gate := [(1, [1])]

private theorem s3WellFormed_positive : s3WellFormed positive 0 := by
  refine ⟨le_rfl, fun j hj => ?_, fun j hj a ha => ?_⟩
  · obtain rfl : j = 0 := by simpa [positive] using hj
    simp [positive, s3ValidGate]
  · obtain rfl : j = 0 := by simpa [positive] using hj
    simp [positive, acGateOfPair, gateInputs] at ha

example : succLiteral positive 0 0 1 = (0, true) := by decide

example : succinctThreeSatDec (bitEncode ((0, positive) : ℕ × List S3Gate)) = true := by
  simp only [succinctThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨s3WellFormed_positive, fun _ => true, fun c hc => ⟨0, by norm_num, ?_⟩⟩
  obtain rfl : c = 0 := by simpa using hc
  decide

/-- Two clauses over two variables: clause `0` is `¬x₀ ∨ ¬x₀ ∨ ¬x₀` and clause `1` is
`x₀ ∨ x₀ ∨ x₀`. The formula is unsatisfiable. -/
private def contradictory : List S3Gate := [(1, [0]), (0, [0])]

example : succLiteral contradictory 1 0 2 = (0, false) := by decide

example : succLiteral contradictory 1 1 2 = (0, true) := by decide

example : succinctThreeSatDec (bitEncode ((1, contradictory) : ℕ × List S3Gate)) = false := by
  simp only [succinctThreeSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, h⟩
  have h₀ : ∀ j < 3, succLiteral contradictory 1 0 j = (0, false) := by decide
  have h₁ : ∀ j < 3, succLiteral contradictory 1 1 j = (0, true) := by decide
  obtain ⟨j, hj, hs⟩ := h 0 (by norm_num)
  obtain ⟨j', hj', hs'⟩ := h 1 (by norm_num)
  rw [h₀ j hj] at hs
  rw [h₁ j' hj'] at hs'
  exact Bool.false_ne_true (hs.symm.trans hs')

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete
