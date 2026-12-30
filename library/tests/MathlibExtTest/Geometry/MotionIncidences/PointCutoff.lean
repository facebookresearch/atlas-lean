/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.PointCutoff

/-! # Light intersections exclude loops and obey the cutoff -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset Line) (L : Line) (k : ℕ) : ¬LightMeet S k L L :=
  fun h => h.1 rfl

example {A B : Line} {S : Finset Line} (h : LightMeet S 2 A B)
    (x : Fin 4 → ℝ) (ha : x ∈ A.val) (hb : x ∈ B.val) (hn : x ≠ 0) :
    (starAt S x).card ≤ 2 :=
  h.small ⟨ha, hb⟩ hn

end MathlibExt.Geometry.MotionIncidences
