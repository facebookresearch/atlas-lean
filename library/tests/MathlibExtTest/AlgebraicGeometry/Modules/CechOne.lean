/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Modules.CechOne
import Mathlib.Tactic

/-!
# Tests for Čech cocycles of sheaves of modules

Every 1-cocycle is a coboundary for a family with one member, and for a nonempty family whose
members are all equal.
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules

universe u

namespace MathlibExtTest.AlgebraicGeometry.Modules.CechOne

variable {X : Scheme.{u}} (F : X.Modules) (V : X.Opens)

example : F.CechVanishes fun _ : Unit ↦ V := fun m hm ↦
  ⟨fun _ ↦ 0, fun () () ↦ by simpa using hm.self ()⟩

example {ι : Type*} (i₀ : ι) : F.CechVanishes fun _ : ι ↦ V := fun m hm ↦ by
  refine ⟨fun i ↦ F.restr (le_inf le_rfl le_rfl) (m i i₀), fun i j ↦ ?_⟩
  have h := congrArg (F.restr (le_inf le_rfl inf_le_left : V ⊓ V ≤ V ⊓ V ⊓ V)) (hm i j i₀)
  simp only [map_add, restr_restr, restr_self] at h
  simp only [restr_restr, restr_self, ← h, add_sub_cancel_right]

end MathlibExtTest.AlgebraicGeometry.Modules.CechOne
