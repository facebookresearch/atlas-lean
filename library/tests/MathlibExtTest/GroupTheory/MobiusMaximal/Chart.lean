/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MobiusMaximal.Chart

open MobiusMaximal

/-- The middle of the chart is the antipode of the omitted point. -/
example : point 0 = -1 := by simp [point, angle]

/-- Every point of the punctured circle is recovered, not just points on one semicircle. -/
example (z : Circle) (hz : z ≠ 1) : ∃ x : ℝ, point x = z := ⟨coord z, point_coord hz⟩

/-- The identity admits an increasing lift and acts increasingly in the chart. -/
example : StrictMono (line (Homeomorph.refl Circle)) :=
  line_strictMono rfl (strictMono_id : StrictMono (id : ℝ → ℝ)) (fun _ => rfl)
