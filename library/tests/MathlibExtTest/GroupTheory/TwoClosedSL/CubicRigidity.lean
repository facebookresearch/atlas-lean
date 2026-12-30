/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.CubicRigidity

open MathlibExt.GroupTheory.TwoClosedSL Matrix MulAction
open scoped MatrixGroups

-- Fixing zero alone would not suffice: three is a nontrivial cube root of one.
example : (3 : ZMod 13) ^ 3 = 1 ∧ (3 : ZMod 13) ≠ 1 := by decide

example (f : ZMod 13 → ZMod 13) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h : ∀ t s, (f t - f s) ^ 3 = (t - s) ^ 3) : f 12 = 12 :=
  rigid_cubes f h0 h1 h 12

-- With the vector action itself the full orbit of the first axis is rigid.
local notation "S" => SL(2, ZMod 13)
local notation "V" => Fin 2 → ZMod 13

example (σ : V → V) (hp : ∀ y z, ∃ g : S, σ y = g • y ∧ σ z = g • z) :
    ∃ g : S, ∀ v : V, v ≠ 0 → σ v = g • v := by
  obtain ⟨g, hg⟩ := vector_orbit_agreement (x := axis) (le_refl upper) (.inl card_upper) hp
  exact ⟨g, fun v hv => hg v (mem_orbit_iff.mpr (exists_frame hv))⟩
