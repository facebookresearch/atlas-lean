/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BetweennessMemNP

/-!
# BETWEENNESS NP membership tests

The tests decide a single triple, two triples that no ordering satisfies, a triple with a
repeated element, a triple with an element out of range, an instance without triples and an
undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.BetweennessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Betweenness

-- `1` between `0` and `2`, among the elements `0, 1, 2`.
private def single : BetweennessInstance := (3, [(0, 1, 2)])

private theorem single_accepted : betweennessDec (bitEncode single) = true := by
  simp only [betweennessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, single], [0, 1, 2], by decide, by simp [single]⟩

-- `1` between `0` and `2`, and `0` between `1` and `2`: no ordering does both.
private def clash : BetweennessInstance := (3, [(0, 1, 2), (1, 0, 2)])

private theorem clash_rejected : betweennessDec (bitEncode clash) = false := by
  classical
  simp only [betweennessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, ord, -, h⟩
  have h₁ := h (0, 1, 2) (by simp [clash])
  have h₂ := h (1, 0, 2) (by simp [clash])
  dsimp only at h₁ h₂
  omega

-- A triple with a repeated element makes the instance malformed.
example : betweennessDec (bitEncode ((3, [(0, 0, 1)]) : BetweennessInstance)) = false := by
  classical
  simp [betweennessDec, WellFormed]

-- So does an element outside `0, …, n - 1`.
example : betweennessDec (bitEncode ((2, [(0, 1, 2)]) : BetweennessInstance)) = false := by
  classical
  simp [betweennessDec, WellFormed]

-- An instance without triples is feasible, even with no elements.
example : betweennessDec (bitEncode ((0, []) : BetweennessInstance)) = true := by
  classical
  simp only [betweennessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], [], by simp, by simp⟩

example : betweennessDec [true] = false := by
  have hd : bitDecode (α := BetweennessInstance) [true] = none := rfl
  simp [betweennessDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧
      R (bitEncode single, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode clash).length →
      R (bitEncode clash, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := betweenness_mem_NP
  refine ⟨p, R, hR, (h _).mp single_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode clash, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [clash_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.BetweennessMemNP
