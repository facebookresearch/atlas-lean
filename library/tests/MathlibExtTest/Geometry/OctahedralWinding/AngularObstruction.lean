/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.AngularObstruction
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

-- With one constant nonzero equation the fiber is empty. The complex
-- residual may even vanish identically in the divisibility theorem.
example (U : Set (Coord 1)) (hU : U ∈ 𝓝 0) :
    ∃ y ∈ U, ∃ t : Finset (Coord 1), (∀ x, x ∈ t ↔ x ∈ Icc 0 1 ∧ (1 : Coord 1) = y) ∧
      (3 : ℤ) ∣ ∑ x ∈ t, jacSign (fun _ => 1) x := by
  obtain ⟨y, hy, t, ht, -, hd⟩ := cyclic_divisibility (n := 1) zero_le_one
    (B := fun _ => 1) (Z := fun _ => 0) (f := fun _ => 1) (w := fun _ => 0)
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun _ _ => ⟨rfl, rfl⟩) (by simp) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => one_ne_zero) hU
  exact ⟨y, hy, t, ht, hd⟩
