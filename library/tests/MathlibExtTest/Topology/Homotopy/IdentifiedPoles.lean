/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.IdentifiedPoles

noncomputable section
open IdentifiedPoles AlgebraicTopology Set Metric
open scoped unitInterval
namespace IdentifiedPolesTest

-- The meridian at half height is not the vertex, yet both vertical edges reach it.
example (t : I) (ht : t.val = 1/2) : ∃ a b : closedBall (0 : Fin 2 → ℝ) 1,
    a.val 0 = -1 ∧ b.val 0 = 1 ∧ a.val 1 = 0 ∧ b.val 1 = 0 ∧ a ≠ b ∧
    square a = square b ∧ square a = meridian (t.val : UnitAddCircle) ∧ square a ≠ vertex := by
  obtain ⟨a,ha,ea⟩ := square_coordinates 0 t
  obtain ⟨b,hb,eb⟩ := square_coordinates 1 t
  have ba : a.val 0 = -1 := by rw [ha]; norm_num
  have bb : b.val 0 = 1 := by rw [hb]; norm_num
  have at0 : a.val 1 = 0 := by rw [ha]; norm_num [ht]
  have bt0 : b.val 1 = 0 := by rw [hb]; norm_num [ht]
  have u : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period _
  change square b = cylinder (((1 : ℝ) : UnitAddCircle),t) at eb
  rw [u] at eb
  refine ⟨a,b,ba,bb,at0,bt0,fun eq ↦ ?_,ea.trans eb.symm,ea.trans (meridian_at t).symm,?_⟩
  · obtain rfl := eq; linarith
  · intro hv; have e := (height_cylinder 0 t).symm.trans (congrArg height (ea.symm.trans hv))
    rw [← meridian_zero] at e
    have bad := e.trans (DFunLike.congr_fun height_meridian 0)
    exact (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := t.val)
      (by rw [ht]; norm_num)).mp bad |> fun h ↦ by linarith

end IdentifiedPolesTest
end
