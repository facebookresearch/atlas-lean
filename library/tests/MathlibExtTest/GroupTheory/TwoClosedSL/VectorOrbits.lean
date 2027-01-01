/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.VectorOrbits

open MathlibExt.GroupTheory.TwoClosedSL Matrix MulAction
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)
local notation "V" => Fin 2 → ZMod 13

-- The genuine vector orbit has trivial multiplier group and no identifications.
example (v : V) (hv : v ≠ 0) : point axis v = v := by
  obtain ⟨g, rfl⟩ := exists_frame hv
  exact point_smul_axis (x := axis) (le_refl upper) g

-- The determinant condition recovers the oriented difference in the affine chart.
example (s t : ZMod 13) : area ![s, 1] ![t, 1] = s - t := by simp [area]

example {Ω : Type} [MulAction S Ω] {x : Ω}
    (hu : upper ≤ stabilizer S x) (hb : stabilizer S x ≤ borel) (v w : V)
    (hv : v ≠ 0) (hw : w ≠ 0) : point x v = point x w ↔
      ∃ a ∈ multipliers (stabilizer S x), v = a • w := by
  refine ⟨scale_of_point_eq hu hb hv hw, ?_⟩
  rintro ⟨a, ha, rfl⟩
  exact point_scale hu hw ha
