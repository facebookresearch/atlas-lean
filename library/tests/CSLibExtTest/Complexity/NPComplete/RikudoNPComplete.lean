/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RikudoNPComplete

namespace MetaMathlibExt.Complexity.NPComplete.Rikudo

open BitstringEncoding ComplexityTheory

/-- Both clauses apply to the same language on raw bitstrings. -/
example : rikudoDec ∈ NP ∧ ∀ L : DecisionProblem, L ∈ NP →
    Cslib.CookLevin.PolyManyOneRed L rikudoDec := rikudo_npComplete

/-- The empty board has an empty numbering but does not induce a connected graph. -/
example : RikudoFeasible ([], [], []) ∧
    rikudoDec (bitEncode (([], [], []) : RikudoInstance)) = false := by
  have h : ¬WellFormed ([], [], []) := by
    intro hw
    obtain ⟨⟨c, hc⟩⟩ := hw.2.1.nonempty
    exact List.not_mem_nil hc
  refine ⟨⟨fun _ => 0, ?_, by simp, by simp, by simp⟩, by simp [rikudoDec, bitDecode_bitEncode, h]⟩
  simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]

/-- On a triangle the two end cells are neighbours, but a prescribed link still requires
consecutive labels. -/
example : ¬RikudoFeasible ([(0, 0), (1, 0), (0, 1)],
    [((0, 0), 1), ((0, 1), 3)], [((0, 0), (0, 1))]) := by
  rintro ⟨s, -, -, pins, links⟩
  have h₁ : s (0, 0) = 1 := pins ((0, 0), 1) (by simp)
  have h₃ : s (0, 1) = 3 := pins ((0, 1), 3) (by simp)
  have h := links ((0, 0), (0, 1)) (by simp)
  simp [h₁, h₃] at h

end MetaMathlibExt.Complexity.NPComplete.Rikudo
