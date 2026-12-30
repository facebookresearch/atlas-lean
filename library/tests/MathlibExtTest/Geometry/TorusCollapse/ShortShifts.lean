/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.ShortShifts

/-! # A short displacement in dimension one with nonzero residue -/

namespace MathlibExt.Geometry.TorusCollapse.Axis

example {l ε r : ℝ} (A : Axis 1 l ε) (hl : 0 ≤ l) (he : 0 < ε) (he' : ε ≤ r / 800)
    (hr : 0 < r) (hr' : r ≤ 1 / 100) :
    ∃ k, (k 0 : ZMod 3) ≠ 0 ∧ A.displacement 0 k ≤ 6 * r := by
  let χ : (Fin 1 → ℤ) →+ ZMod 3 :=
    { toFun := fun k => k 0
      map_zero' := by simp
      map_add' := by intros; simp }
  exact A.short χ ⟨fun _ => 1, by simp [χ]⟩ he he' hr hr' ⟨le_rfl, hl⟩

end MathlibExt.Geometry.TorusCollapse.Axis
