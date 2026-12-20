/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.BilliardTablesAndFlows
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Module

/-!
# Tests for billiard tables and billiard flows

The open unit disk is a billiard table: at each boundary point `q` the inward unit normal is
`-q`, given by the defining function `1 - ‖x‖²`. So it carries a billiard flow, and every billiard
flow on it moves the centre with velocity `e₁` to the point `e₁ / 2` with the same velocity in
time `1 / 2`.
-/

namespace MathlibExtTest.Dynamics.BilliardTablesAndFlows

open _root_.WantedExt.Dynamics.BilliardTablesAndFlows Set

/-- The open unit disk in the plane. -/
noncomputable def disk : Set Plane := Metric.ball 0 1

-- At a boundary point `q` of the unit disk, `-q` is the inward unit normal.
theorem isInwardUnitNormal_disk {q : Plane} (hq : q ∈ frontier disk) :
    IsInwardUnitNormal disk q (-q) := by
  have hq1 : ‖q‖ = 1 := by
    rw [disk, frontier_ball (0 : Plane) one_ne_zero, mem_sphere_zero_iff_norm] at hq
    exact hq
  have hderiv : HasFDerivAt (fun x : Plane => 1 - ‖x‖ ^ 2) (-(2 • innerSL ℝ q)) q := by
    simpa using (hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_sub (1 : ℝ)
  refine ⟨hq, by rw [norm_neg, hq1], univ, isOpen_univ, mem_univ q, fun x => 1 - ‖x‖ ^ 2,
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn, by norm_num [hq1],
    fun x _ => ?_, 2, two_pos, fun w => ?_⟩
  · rw [disk, Metric.mem_ball, dist_zero_right, sub_pos]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · rw [hderiv.fderiv]
    simp [inner_neg_left]

-- The unit disk is a billiard table, with no singular point.
theorem isBilliardTable_disk : IsBilliardTable disk :=
  ⟨Metric.isOpen_ball, (convex_ball (0 : Plane) 1).isConnected (Metric.nonempty_ball.mpr one_pos),
    Metric.isBounded_ball,
    Set.finite_empty.subset fun q hq => hq.2 ⟨-q, isInwardUnitNormal_disk hq.1⟩⟩

-- So the unit disk carries a billiard flow.
example : Nonempty (BilliardFlow disk) := billiard_flow disk isBilliardTable_disk

/-- The first unit coordinate vector of the plane. -/
noncomputable def e₁ : Plane := EuclideanSpace.single 0 1

theorem norm_e₁ : ‖e₁‖ = 1 := by
  simp [e₁]

theorem smul_e₁_mem_disk {s : ℝ} (hs : s ∈ Ioo (-1) 1) : s • e₁ ∈ disk := by
  rw [disk, Metric.mem_ball, dist_zero_right, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs,
    abs_lt]
  exact hs

/-- The straight path through the centre of the unit disk with velocity `e₁`. -/
noncomputable def diameter : RegularPath disk where
  timeDomain := Ioo (-1) 1
  open_timeDomain := isOpen_Ioo
  interval_timeDomain := ordConnected_Ioo
  position := fun s => s • e₁
  velocity := fun _ => e₁
  continuous_position := (continuous_id.smul continuous_const).continuousOn
  position_mem := fun _ hs => subset_closure (smul_e₁_mem_disk hs)
  unit_speed := fun _ _ => norm_e₁
  avoids_singularities := fun _ hs hsing =>
    Set.eq_empty_iff_forall_notMem.mp Metric.isOpen_ball.inter_frontier_eq _
      ⟨smul_e₁_mem_disk hs, hsing.1⟩
  free_flight := fun _ _ _ _ _ _ => ⟨by module, fun _ _ => ⟨by module, rfl⟩⟩
  collision := fun _ hs hfr =>
    (Set.eq_empty_iff_forall_notMem.mp Metric.isOpen_ball.inter_frontier_eq _
      ⟨smul_e₁_mem_disk hs, hfr⟩).elim

/-- The centre of the unit disk with velocity `e₁`. -/
noncomputable def centre : PhaseSpace disk :=
  ⟨(0, e₁), by simpa [disk] using norm_e₁⟩

/-- The point `e₁ / 2` of the unit disk with velocity `e₁`. -/
noncomputable def halfway : PhaseSpace disk :=
  ⟨((1 / 2 : ℝ) • e₁, e₁), smul_e₁_mem_disk ⟨by norm_num, by norm_num⟩, norm_e₁⟩

-- Every billiard flow on the unit disk moves the centre with velocity `e₁` to `e₁ / 2` in time
-- `1 / 2`.
example (φ : BilliardFlow disk) : halfway ∈ φ.evolve (1 / 2) centre :=
  (φ.graph _ _ _).mpr ⟨diameter, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by simp [diameter, centre], rfl, rfl, rfl⟩

end MathlibExtTest.Dynamics.BilliardTablesAndFlows
