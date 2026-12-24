/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ReedMullerMajorityLogicDecoding

namespace Cslib.CodingTheory.ReedMuller

open Cslib.Decidability

-- At exactly half the distance a repetition word can tie. The uniform machine still
-- has to halt with the specified zero vote, including the coefficient outside the order.
example : ∃ (p : List RAMInstr) (C : ℕ),
    let s := ramExecN p (C * 2 ^ 2) (ramInit [1, 0, 1, 0])
    p.length ≤ s.pc ∧ s.regs 0 = 0 ∧ s.regs 1 = 0 := by
  obtain ⟨p, C, h⟩ := majorityLogicDecoding
  let w (X : Finset (Fin 1)) : ZMod 2 := if X = ∅ then 1 else 0
  have out := ((h 1 0 (by decide)).2 w).1
  refine ⟨p, C, out.1, ?_, ?_⟩
  · exact (out.2 (0 : Fin 2)).trans (by decide)
  · exact (out.2 (1 : Fin 2)).trans (by decide)

-- Recover every coefficient of 1 + X₀ after corrupting the origin in RM(1,3).
private def affineCoeff (S : Finset (Fin 3)) : ZMod 2 := if S = ∅ ∨ S = {0} then 1 else 0
private def flipped (X : Finset (Fin 3)) : ZMod 2 := if X = ∅ ∨ 0 ∈ X then 0 else 1

example : majorityLogicDecode 1 flipped = affineCoeff := by
  obtain ⟨_, _, h⟩ := majorityLogicDecoding
  apply ((h 3 1 (by decide)).2 flipped).2 affineCoeff
  · intro S hS
    have h₀ : S ≠ ∅ := by rintro rfl; simp at hS
    have h₁ : S ≠ {0} := by rintro rfl; simp at hS
    simp [affineCoeff, h₀, h₁]
  · decide

end Cslib.CodingTheory.ReedMuller
