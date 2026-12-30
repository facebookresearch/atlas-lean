/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FlagChains
import Mathlib.Algebra.Field.ZMod

namespace FreeGroup.FixedInertia.Tests

-- The two identical faces of a degenerate edge cancel in characteristic two.
example (i : Fin 3) :
    faces (Flag.atom (ZMod 2) (· ≤ ·) 1) [i, i] = 0 := by
  simp [faces]

-- Every cycle of positive dimension in an ordered triangle bounds.
example (n : ℕ) (z : Flag.Chains (ZMod 3) (fun i j : Fin 3 => i ≤ j) (n + 2))
    (hz : Flag.boundary (ZMod 3) (· ≤ ·) (n + 1) z = 0) :
    ∃ y, Flag.boundary (ZMod 3) (· ≤ ·) (n + 2) y = z := by
  apply Flag.exact_of_contraction _ _ (fun _ _ => le_antisymm) _ n z hz
  intro S
  refine ⟨0, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)⟩
  exact ⟨fun x _ => Fin.zero_le x, fun x _ y _ h => ⟨le_rfl, Fin.zero_le _, h⟩⟩

end FreeGroup.FixedInertia.Tests
