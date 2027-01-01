/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.HananGridMinimum

/-! Boundary cases of the grid minimum: no axes, and a positive unrestricted optimum on a line. -/

namespace RectilinearSteiner.Test

open Finset SimpleGraph

example (p : Fin 0 → ℝ) : exhaustiveLength {p} (singleton_nonempty _) = 0 :=
  (hananGrid_minimum {p} _).unique (isLeast_steinerCosts_singleton p)

private abbrev Line := Fin 1 → ℝ
private noncomputable def ends : Finset Line := {0, 1}

-- In one dimension a grid coordinate determines the entire point.
private theorem grid_ends : hananGrid ends = ends := by
  refine Subset.antisymm ?_ (subset_hananGrid _)
  intro q hq
  obtain ⟨p, hp, he⟩ := mem_hananGrid.mp hq 0
  have heq : p = q := funext fun i => Subsingleton.elim i 0 ▸ he
  exact heq ▸ hp

-- This lower bound is against arbitrary off-grid Steiner vertices, not just trees on {0, 1}.
example : IsLeast (steinerCosts ends) 1 := by
  classical
  have hne : ends.Nonempty := by simp [ends]
  obtain ⟨V, hSV, hgrid, c, hc, hmin⟩ :=
    (grid_optimum_iff_exhaustive ends hne).mpr (hananGrid_minimum ends hne)
  rw [grid_ends] at hgrid
  obtain rfl := Subset.antisymm hgrid hSV
  obtain ⟨G, hG, rfl⟩ := mem_spanningCosts.mp hc
  have h01 : (0 : Line) ≠ 1 := fun h => zero_ne_one (congrFun h 0)
  have hcard : ends.card = 2 := by simp [ends, h01]
  rw [hG.edgeWeightSum_of_eq_const _ 1 ?_, Fintype.card_coe, hcard] at hmin
  · simpa using hmin
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : a.val ≠ b.val := fun h => (he : G.Adj a b).ne (Subtype.ext h)
      have ha : a.val = 0 ∨ a.val = 1 := by simpa [ends] using a.prop
      have hb : b.val = 0 ∨ b.val = 1 := by simpa [ends] using b.prop
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [rectilinearWeight_mk, ha, hb] at hab ⊢

end RectilinearSteiner.Test
