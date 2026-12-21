/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ForeheadMajorityParity
meta import MathlibExt.Complexity.ForeheadMajorityParity
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

open Communication.MajorityParity

-- Counting all positions at which a player knows the majority would get this wrong:
-- three visible 00 pairs determine the majority, but none contributes a one.
#guard answer (n := 1) ![0] ![0] ![0] = 0
#guard answer (n := 2) ![0,1] ![1,1] ![0,0] = 1
#guard answer (n := 3) ![0,1,1] ![1,0,1] ![1,1,0] = 1

-- Width one really is an exception to the three-bit lower bound: the player missing x
-- writes y(0), then the player missing y knows all inputs and can write the answer.
private abbrev W := Fin 1 → ZMod 2
private def first (_ y _ : W) := y 0
private def last (b : ZMod 2) (x _ z : W) := answer x (fun _ ↦ b) z

example : Local first ∧ (∀ b, Local (last b)) ∧
    ∀ x y z, answer x y z = last (first x y z) x y z := by
  refine ⟨Or.inl ⟨fun y _ ↦ y 0, fun _ _ _ ↦ rfl⟩,
    fun b ↦ Or.inr (.inl ⟨fun z x ↦ answer x (fun _ ↦ b) z, fun _ _ _ ↦ rfl⟩), ?_⟩
  intro x y z; change answer x y z = answer x (fun _ ↦ y 0) z
  congr 1; funext i; exact congrArg y (Subsingleton.elim i 0)
