/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.StarCollapse.Approximation
import MathlibExt.Topology.Quotient.StarCollapse.Ball
import MathlibExt.Topology.Quotient.StarCollapse.Plane
import Mathlib.Tactic

/-!
# Marked planar quotients and quantitative radial tests
-/

noncomputable section
open Set Metric Filter NormedSpace Topology.StarCollapse
open scoped Convex unitInterval
open MovingSofa (unitSquare)
namespace StarCollapseTest

local notation "D" => closedBall (0 : ℂ) 1
local notation "Q[" A "]" => Quot (fun x y : ℂ => x = y ∨ x ∈ A ∧ y ∈ A)

example (a b : ℂ) : Nonempty (Q[segment ℝ a b] ≃ₜ ℂ) :=
  (planar_models a b (fun _ : Unit => b)).1
example : Nonempty (Q[D] ≃ₜ ℂ) := (planar_models 0 1 (fun _ : Unit => 1)).2.1
example : Nonempty (Q[unitSquare] ≃ₜ ℂ) := (planar_models 0 1 (fun _ : Unit => 1)).2.2.1
example (z : Fin 3 → ℂ) : Nonempty (Q[⋃ i, segment ℝ 0 (z i)] ≃ₜ ℂ) :=
  (planar_models 0 1 z).2.2.2
example : (1 + Complex.I : ℂ) ∈ unitSquare := by norm_num [square_mem]
example : (1 + Complex.I : ℂ) ∉ D := by
  intro H; change dist (1 + Complex.I) 0 ≤ 1 at H; rw [dist_zero_right] at H
  have e := Complex.sq_norm (1 + Complex.I)
  norm_num [Complex.normSq_apply] at e; nlinarith [norm_nonneg (1 + Complex.I)]

example (x : ℂ) : dist (radial 0 D 1 x) 0 = max (‖x‖ - 1) 0 := by
  rw [radial_dist (mem_closedBall_self zero_le_one)]; simp [radius, ball_distance zero_le_one]
example (u : ℂ) (h : ‖u‖ = 1) : radial 0 D 1 ((3 : ℝ) • u) = (2 : ℝ) • u := by
  rw [ball_formula zero_le_one]
  simp only [sub_zero, dist_zero_right, zero_add, normalize_smul_of_pos (by norm_num : (0 : ℝ) < 3),
    normalize_eq_self_of_norm_eq_one h, norm_smul, h, mul_one]; norm_num
example (x : ℂ) (hx : x ∈ D) (t : I) : radial 0 D t x = (1 - t.val) • x := by
  simpa using on_set (a := (0 : ℂ)) hx t
example (s : Setoid ℂ) (h : ∀ x y, s x y ↔ x = y ∨ x ∈ D ∧ y ∈ D) : Quotient s ≃ₜ ℂ :=
  quotientHomeomorph ((convex_closedBall ..).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) (isCompact_closedBall ..) s.r h
example (t : I) (ht : t < 1) : IsHomeomorph (radial 0 D t) :=
  before_homeo ((convex_closedBall ..).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) (isCompact_closedBall ..) ht
example : ¬ Function.Injective (radial 0 D 1) := by
  intro h; apply (zero_ne_one : (0 : ℂ) ≠ 1); apply h
  apply (final_fiber ((convex_closedBall ..).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) isClosed_closedBall ..).mpr
  right; norm_num [mem_closedBall]
example : ∃ f : ℕ → ℂ ≃ₜ ℂ, TendstoUniformly (fun n => ⇑(f n)) (radial 0 D 1) atTop :=
  near_homeomorphism ((convex_closedBall ..).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) (isCompact_closedBall ..)

-- Translated and degenerate examples: the coordinates are centered at a, not the origin.
example (a x : ℝ) (t : I) : radial a {a} t x = x := by
  have H : radius a {a} t x = ‖x - a‖ := by
    rw [radius, infDist_singleton, ← add_mul, sub_add_cancel, one_mul, dist_eq_norm]
  rw [radial, H, norm_smul_normalize]; abel
example (a : ℝ) (r : ℝ) (hr : 0 ≤ r) (y : ↥({a}ᶜ : Set ℝ)) :
    ((complement ((convex_closedBall a r).starConvex (mem_closedBall_self hr))
      (mem_closedBall_self hr) (isCompact_closedBall a r)).symm y).val =
      a + (dist y.val a + r) • NormedSpace.normalize (y.val - a) := inverse_at hr y
example (a : ℝ) (r : ℝ) (hr : 0 ≤ r) (x : ℝ) (t : I) :
    dist (radial a (closedBall a r) t x) (radial a (closedBall a r) 1 x) ≤ (1 - t.val) * r :=
  error_le (isCompact_closedBall ..) (mem_closedBall_self hr) Subset.rfl x t

end StarCollapseTest
