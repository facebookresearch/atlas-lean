/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.PuncturedTorusSpine
import Mathlib.Tactic

/-! The retraction on a square ray, at a torus seam, and on a whole two-dimensional face. -/

open PuncturedTorus Set Metric unitInterval
noncomputable section
namespace PuncturedTorusSpineTest

private def vec : Fin 2 → ℝ := ![1 / 2, -(1 / 4)]
private lemma len : ‖vec‖ = 1 / 2 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro i; fin_cases i <;> norm_num [vec]
  · have bound := norm_le_pi_norm vec 0
    simpa [vec] using bound
private def v : Cube (Fin 2) := ⟨vec, mem_closedBall_zero_iff.mpr (len.le.trans (by norm_num))⟩
private lemma nz : v.val ≠ 0 := norm_pos_iff.mp (by change 0 < ‖vec‖; rw [len]; norm_num)

-- (3/4,3/8) on the torus reaches (0,1/4); the other coordinate does not collapse.
example : (squarePoint v nz).val = (((3/4 : ℝ) : UnitAddCircle), ((3/8 : ℝ) : UnitAddCircle)) ∧
    (axesRetract (squarePoint v nz)).val = (0, ((1/4 : ℝ) : UnitAddCircle)) := by
  constructor
  · rw [squarePoint_val]; norm_num [project_apply, v, vec]
  · rw [axes_formula, show ‖v.val‖ = 1 / 2 from len]
    norm_num [v, vec, AddCircle.coe_period]

-- The endpoints +1 and -1 in the first centered coordinate are the same seam.
private def side (a : ℝ) (h : |a| ≤ 1) : Cube (Fin 2) := ⟨![a, (1 / 3 : ℝ)], by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i <;> first | exact h | norm_num⟩

example (t : I) :
    let plus := side 1 (by norm_num)
    let minus := side (-1) (by norm_num)
    project plus = project minus ∧
    ∀ h : plus.val ≠ 0, (motion (t, cubePoint plus h)).val = project minus := by
  intro plus minus
  have eq : project plus = project minus := by
    funext i; fin_cases i <;> norm_num [project_apply, plus, minus, side, AddCircle.coe_period]
  refine ⟨eq, fun h ↦ ?_⟩
  have hs : (cubePoint plus h).val ∈ spine (Fin 2) :=
    ⟨0, by change project plus 0 = 0; norm_num [project_apply, plus, side, AddCircle.coe_period]⟩
  exact (congrArg Subtype.val (motion_fixed t hs)).trans eq

-- In dimension three it fixes an entire coordinate two-torus, not just three circles.
example (a b : UnitAddCircle) (t : I) :
    let z : spine (Fin 3) := ⟨![a, 0, b], 1, rfl⟩
    motion (t, inclusion z) = inclusion z := by
  intro z; exact motion_fixed t (by rw [inclusion_val]; exact z.property)

end PuncturedTorusSpineTest
