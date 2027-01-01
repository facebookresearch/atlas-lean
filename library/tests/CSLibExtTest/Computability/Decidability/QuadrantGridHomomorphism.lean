/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.QuadrantGridHomomorphism

open Cslib.Decidability Cslib.QuadrantTilingWanted

-- At (false, true) both (false, false) and (false, true) are horizontal successors.
-- Vertical steps forget the second coordinate, so the grid map can identify points.
example :
    let H := fun a b : Bool × Bool => b.1 = a.1 ∧ (a.2 = false → b.2 = false)
    let V := fun a b : Bool × Bool => b = (!a.1, false)
    HasQuadrantTiling (Bool × Bool) {p | H p.1 p.2} {p | V p.1 p.2} := by
  intro H V
  apply hasQuadrantTiling_of_striped_grid H V {a | a.1 = true}
    ({(false, false)} ∪ {(true, false)}) {(false, false)} {(true, false)}
  · exact fun a => ⟨a, rfl, id⟩
  · exact fun a => ⟨(!a.1, false), rfl⟩
  · rintro a b c d e rfl hc hd rfl
    exact Prod.ext (hc.1.trans (congrArg Bool.not hd.1.symm)) (hc.2 rfl)
  · exact ⟨(false, false), (true, false), by decide, rfl, rfl, rfl⟩
  · exact fun _ _ h => iff_of_eq (congrArg (· = true) h.1.symm)
  · rintro ⟨x, y⟩ b rfl
    change x = true ↔ (!x) ≠ true
    cases x <;> decide

-- Translation by one and by two on an infinite domain.
example : HasQuadrantTiling ℕ {p | p.2 = p.1 + 1} {p | p.2 = p.1 + 2} := by
  apply hasQuadrantTiling_of_commuting_square (fun a b => b = a + 1) (fun a b => b = a + 2)
  · exact fun a => ⟨_, rfl⟩
  · exact fun a => ⟨_, rfl⟩
  · rintro a b c d e rfl rfl rfl rfl
    rfl
