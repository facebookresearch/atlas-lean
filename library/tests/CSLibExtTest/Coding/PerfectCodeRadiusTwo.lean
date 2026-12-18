/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PerfectCodeRadiusTwo
import CSLibExt.Coding.Hamming74

/-! # Complete local lists for the Hamming code of length seven -/

namespace Cslib.CodingTheory.PerfectCodeTests

open Hamming74 PerfectCode Finset

private abbrev Word := Fin 7 → ZMod 2
private def e : Word := ![1, 0, 0, 0, 0, 0, 0]
private abbrev C : Set Word := code
private abbrev nearby (x : Word) (r : ℕ) : Set Word := {w | w ∈ C ∧ hammingDist x w ≤ r}

private lemma e_out : e ∉ C := by
  change e ∉ LinearCode.ofParityCheck H
  rw [LinearCode.mem_ofParityCheck]
  decide

-- Changing the center from 0000000 to 1000000 changes the radius-two list size from one to four.
example : (nearby 0 2).ncard = 1 ∧ (nearby e 1).ncard = 1 ∧ (nearby e 2).ncard = 4 := by
  have h := (radius_two_lists C existsUnique_hammingDist_le_one).1
  exact ⟨(h 0).2.1 code.zero_mem, (h e).1, ((h e).2.2 e_out).2⟩

private def four : Finset Word :=
  {0, ![1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 1, 1]}

-- These four candidates are the entire list, not just four words inside the ball.
example : nearby e 2 = (four : Set Word) := by
  apply Set.eq_of_subset_of_ncard_le _ _ |>.symm
  · intro w hw
    have h : ∀ w ∈ four, LinearCode.syndrome H w = 0 ∧ hammingDist e w ≤ 2 := by decide +kernel
    exact ⟨LinearCode.mem_ofParityCheck.mpr (h w hw).1, (h w hw).2⟩
  · rw [Set.ncard_coe_finset]
    have h := (((radius_two_lists C existsUnique_hammingDist_le_one).1 e).2.2 e_out).2
    exact h.le.trans (by decide : 4 ≤ four.card)

end Cslib.CodingTheory.PerfectCodeTests
