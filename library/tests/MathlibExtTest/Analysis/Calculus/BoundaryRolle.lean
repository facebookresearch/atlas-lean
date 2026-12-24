/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.BoundaryRolle
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Metric BoundaryRolle

-- An affine upper support at an interior maximum of a parabola on an asymmetric interval.
example : ∃ p ∈ Ioo (-1 : ℝ) 2, HasFDerivAt (fun x : ℝ => -(x ^ 2)) (0 : ℝ →L[ℝ] ℝ) p ∧
    ∀ x ∈ Icc (-1 : ℝ) 2, -(x ^ 2) ≤ -(p ^ 2) := by
  have H := exists_affine_contact (f := fun x : ℝ => -(x ^ 2)) isCompact_Icc (by fun_prop)
    (by fun_prop) 0 (a := 0) (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 2) (by
      rw [frontier_Icc (by norm_num)]; intro y hy
      rcases hy with rfl | hy
      · norm_num
      · obtain rfl : y = 2 := hy; norm_num)
  simpa [interior_Icc] using H

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- Lebl II Exercise 8.3.10, p. 45: both coordinate partials vanish at the same interior point.
example (f : Plane → ℝ) (hf : Differentiable ℝ f)
    (hb : ∀ y : Plane, (y 0) ^ 2 + (y 1) ^ 2 = 1 → f y = 0) :
    ∃ p : Plane, ‖p‖ < 1 ∧ ∀ i : Fin 2, lineDeriv ℝ f p (EuclideanSpace.single i 1) = 0 := by
  have he : EqOn f (fun _ => 0) (frontier (closedBall (0 : Plane) 1)) := by
    intro y hy
    have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hy)
    apply hb
    have H := EuclideanSpace.norm_sq_eq y
    rw [hy'] at H
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using H.symm
  obtain ⟨p, hp, hD⟩ := exists_matching_derivatives (isCompact_closedBall (0 : Plane) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hf.continuous.continuousOn
    continuousOn_const hf.differentiableOn (differentiableOn_const (0 : ℝ)) he
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hp
  rw [fderiv_const_apply] at hD
  exact ⟨p, hp, fun i => by rw [((hf p).hasFDerivAt.hasLineDerivAt _).lineDeriv, hD]; rfl⟩

-- A nonzero slope: the two boundary values are zero but the center height is two.
example : ∃ p ∈ ball (0 : ℝ) 1, HasFDerivAt (fun x : ℝ => 2 - 2 * x ^ 2)
    (ContinuousLinearMap.id ℝ ℝ) p := by
  obtain ⟨p, hp, hD, -⟩ := ball_of_slopes (f := fun x : ℝ => 2 - 2 * x ^ 2) (a := 0) (R := 1)
    (m := 0) one_pos (by fun_prop) (by fun_prop) (by
      intro y hy
      have h : |y| = 1 := mem_sphere_zero_iff_norm.mp hy
      have hh := congrArg (fun r : ℝ => r ^ 2) h
      rw [sq_abs] at hh; nlinarith) (ContinuousLinearMap.id ℝ ℝ) (by norm_num)
  exact ⟨p, hp, hD⟩
