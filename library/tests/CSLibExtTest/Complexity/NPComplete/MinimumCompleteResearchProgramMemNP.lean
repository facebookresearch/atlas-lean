/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramMemNP
import Mathlib.Tactic.FinCases

/-!
# MINIMUM COMPLETE RESEARCH PROGRAM membership tests

A single classification suffices along a repeated pair. Omitting a transitive pair, however,
invalidates even a program whose budget covers every problem.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCompleteResearchProgramMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode (2, [(0, 1), (0, 1)], 1)).length ∧
      R (bitEncode (2, [(0, 1), (0, 1)], 1), w) = true) ∧
    (∀ w, w.length ≤ p.eval (bitEncode (3, [(0, 1), (1, 2)], 3)).length →
      R (bitEncode (3, [(0, 1), (1, 2)], 3), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumCompleteResearchProgram_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, fun w hw => ?_⟩
  · simp only [minimumCompleteResearchProgramDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp, ?_⟩, {0}, by simp, fun _ => true, fun y => ⟨?_, ?_⟩⟩
    · refine { irrefl := ?_, trans := ?_ }
      · intro a ha
        simp [Lt] at ha
        omega
      · intro a b c hab hbc
        simp [Lt] at hab hbc
        omega
    · left
      refine ⟨0, by simp, rfl, ?_⟩
      fin_cases y <;> simp [Lt]
    · rintro ⟨-, x, -, hx, -⟩
      contradiction
  · apply Bool.eq_false_iff.mpr
    intro hr
    have ha := (h _).mpr ⟨w, hw, hr⟩
    simp only [minimumCompleteResearchProgramDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    have h02 := ha.1.2.trans 0 1 2 (by simp [Lt]) (by simp [Lt])
    simp [Lt] at h02

end CSLibExtTest.Complexity.NPComplete.MinimumCompleteResearchProgramMemNP
