/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.AxisPowerTorus
import Mathlib.Tactic

open AxisPowerTorus

-- The two kernels, finite for positive fold orders, share their zero class across the axes,
-- but no others.
example (m n : ℕ) (x y : UnitAddCircle) :
    project m n (x, 0) = project m n (0, y) ↔ m • x = 0 ∧ n • y = 0 := by
  rw [project_eq]; constructor
  · rintro (e | ⟨_, _, l, r⟩)
    · exact ⟨(congrArg (fun p ↦ m • p.1) e).trans (smul_zero _),
        (congrArg (fun p ↦ n • p.2) e.symm).trans (smul_zero _)⟩
    · exact ⟨l.trans (smul_zero _), r.symm.trans (smul_zero _)⟩
  · rintro ⟨l, r⟩; exact Or.inr ⟨Or.inr rfl, Or.inl rfl, l.trans (smul_zero _).symm,
      (smul_zero _).trans r.symm⟩
