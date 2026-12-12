/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.Variational.NewtonMinimalResistance

/-!
# Clients for boundary vanishing in Newton's minimal-resistance problem

On the closed unit disk, the reciprocal-square integrand meets the growth condition
and each support face at a frontier point is a singleton. A constant positive integrand
fails the growth condition and admits a minimizer that is positive on the frontier.
-/

open Complex MeasureTheory Metric Set
open scoped RealInnerProductSpace

private noncomputable abbrev disk : Set ℂ := closedBall 0 1

private noncomputable def inverseSquare (z : ℂ) : ℝ := ((1 + ‖z‖) ^ 2)⁻¹

private theorem inverseSquare_growth : HasNewtonResistanceGrowth inverseSquare := by
  intro N hN
  refine ⟨N⁻¹, inv_pos.mpr hN, ?_⟩
  intro x y hy hxy
  let a := 1 + ‖x‖
  let b := ‖y‖
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hb' : 0 < 1 + b := by positivity
  have hNa : N * a < b := by
    have h := (div_lt_div_iff₀ hb hN).mp (show a / b < 1 / N by simpa using hxy)
    simpa [mul_comm] using h
  have hprod : N * a * b < (1 + b) ^ 2 :=
    (mul_lt_mul_of_pos_right hNa hb).trans_le (by nlinarith)
  change N < (a * (a ^ 2)⁻¹) / (b * ((1 + b) ^ 2)⁻¹)
  have haInv : a * (a ^ 2)⁻¹ = a⁻¹ := by field_simp
  rw [haInv, lt_div_iff₀ (mul_pos hb (inv_pos.mpr (sq_pos_of_pos hb')))]
  rw [← div_eq_mul_inv, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hb')]
  rw [← div_eq_inv_mul, lt_div_iff₀ ha]
  simpa [mul_right_comm] using hprod

private theorem disk_support (p : ℂ) (hp : ‖p‖ = 1) : HasRegularSupportFace disk p := by
  have hpp : ⟪p, p⟫ = 1 := inner_self_eq_one_of_norm_eq_one hp
  have hnormal : IsUnitSupportNormal disk p p := isUnitSupportNormal_iff.mpr ⟨hp, by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa [disk, mem_closedBall, dist_zero_right] using hx
    simpa [hp, hpp] using (real_inner_le_norm p x).trans (by simpa [hp] using hx')⟩
  have hregular : HasUniqueUnitSupportNormal disk p := by
    refine ⟨p, hnormal, ?_⟩
    intro n hn
    have ⟨hnorm, hmax⟩ := isUnitSupportNormal_iff.mp hn
    have hnd : n ∈ disk := by simp [disk, mem_closedBall, dist_zero_right, hnorm]
    have hnn : ⟪n, n⟫ = 1 := inner_self_eq_one_of_norm_eq_one hnorm
    have hpMax : 1 ≤ ⟪n, p⟫ := hnn ▸ isMaxOn_iff.mp hmax n hnd
    exact (inner_eq_one_iff_of_norm_eq_one hnorm hp).mp
      (le_antisymm (real_inner_le_one_of_norm_eq_one hnorm hp) hpMax)
  refine ⟨hregular, p, p, p, hnormal, ?_, hregular, hregular⟩
  rw [segment_same]
  ext x
  constructor
  · rintro ⟨hx, hxp⟩
    have hx' : ‖x‖ ≤ ‖p‖ := by simpa [hp, disk, mem_closedBall, dist_zero_right] using hx
    have hinner : ⟪p, x⟫ = 1 := by
      rwa [inner_sub_right, hpp, sub_eq_zero] at hxp
    apply mem_singleton_iff.mpr
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) hx'
    change ⟪x, p⟫ = ‖p‖ ^ 2
    simpa [real_inner_comm, hp] using hinner
  · rintro (rfl : x = p)
    exact ⟨by simp [disk, mem_closedBall, dist_zero_right, hp], by simp⟩

private theorem disk_frontier (p : ℂ) (hp : ‖p‖ = 1) : p ∈ frontier disk := by
  rw [disk, frontier_closedBall _ one_ne_zero]
  simpa [mem_sphere, dist_zero_right] using hp

-- The disk and integrand discharge the analytic and geometric hypotheses for a client.
private theorem minimizer_zero_on_disk_frontier {u : ℂ → ℝ} (hu : MinimizesNewtonResistance disk 1 inverseSquare u)
    {p : ℂ} (hp : ‖p‖ = 1) : u p = 0 := by
  have hcompact : IsCompact disk := isCompact_closedBall _ _
  have hinterior : (interior disk).Nonempty :=
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  have hcont : Continuous inverseSquare := by
    unfold inverseSquare
    apply ((continuous_const.add continuous_norm).pow 2).inv₀
    intro z
    exact pow_ne_zero _ (by positivity : (1 + ‖z‖ : ℝ) ≠ 0)
  exact hu.eq_zero_of_mem_frontier hcompact hcompact.isBounded (convex_closedBall _ _)
    hinterior zero_lt_one hcont
    (fun x => by unfold inverseSquare; positivity)
    inverseSquare_growth (disk_frontier p hp) (disk_support p hp)

private theorem constant_cost (u : ℂ → ℝ) :
    newtonResistance disk (fun _ => 1) u = volume.real disk := by
  simp [newtonResistance, smul_eq_mul]

private theorem constant_minimizer :
    MinimizesNewtonResistance disk 1 (fun _ => 1) (fun _ => 1) := by
  refine minimizesNewtonResistance_iff.mpr ⟨isNewtonResistanceAdmissible_iff.mpr ⟨
    concaveOn_const _ (convex_closedBall _ _), fun _ _ => ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
  intro v _
  rw [constant_cost, constant_cost]

private theorem constant_not_growth : ¬HasNewtonResistanceGrowth (fun _ => 1) := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := h 2 (by norm_num)
  let r := max 1 (2 / δ)
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hyr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hsmall : (1 + ‖(0 : ℂ)‖) / ‖(r : ℂ)‖ < δ := by
    rw [hyr, norm_zero, add_zero, div_lt_iff₀ hr]
    have hmul := (div_le_iff₀ hδ).mp (le_max_right 1 (2 / δ))
    linarith
  have hlarge := hbound 0 (r : ℂ) (by exact_mod_cast hr.ne') hsmall
  simp only [norm_zero, add_zero, mul_one, hyr] at hlarge
  have hr2 : 2 * r < 1 := (lt_div_iff₀ hr).mp hlarge
  linarith [le_max_left 1 (2 / δ)]

-- The zero profile is also a minimizer for the constant integrand: it has the same cost
-- as the constant profile, and it is admissible on the closed unit disk.
private theorem zero_minimizer :
    MinimizesNewtonResistance disk 1 (fun _ => 1) (fun _ => 0) := by
  refine minimizesNewtonResistance_iff.mpr ⟨isNewtonResistanceAdmissible_iff.mpr ⟨
    concaveOn_const _ (convex_closedBall _ _), fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  intro v _
  rw [constant_cost, constant_cost]

-- With the growth hypothesis removed, all other premises can hold at a positive boundary value.
private theorem positive_disk_minimizer_without_growth :
    ∃ u : ℂ → ℝ, MinimizesNewtonResistance disk 1 (fun _ => 1) u ∧
      (1 : ℂ) ∈ frontier disk ∧ HasRegularSupportFace disk 1 ∧ u 1 ≠ 0 ∧
      ¬HasNewtonResistanceGrowth (fun _ => 1) :=
  ⟨fun _ => 1, constant_minimizer, disk_frontier 1 (by simp), disk_support 1 (by simp),
    one_ne_zero, constant_not_growth⟩
