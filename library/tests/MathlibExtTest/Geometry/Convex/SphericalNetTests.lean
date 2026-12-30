/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.SphericalNet
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Tactic.NormNum

/-! # Norm estimates on the two-point sphere in dimension one -/

namespace MathlibExt.Geometry.Convex

-- In dimension one the two unit vectors form a net at either radius below.
example :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (1 / 3 ≤ ‖e‖ ∧ ‖e‖ ≤ 5 / 3) ∧ (-(1 / 2) ≤ ‖-e‖ ∧ ‖-e‖ ≤ 5 / 2) := by
  classical
  intro e
  let N : Finset (EuclideanSpace ℝ (Fin 1)) := {e, -e}
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have hunit : ∀ x ∈ N, ‖x‖ = 1 := by
    intro x hx
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [he]
  have hmem (x : EuclideanSpace ℝ (Fin 1)) (hx : ‖x‖ = 1) : x ∈ N := by
    have h : |x 0| = 1 := by
      simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hx
    simp only [N, Finset.mem_insert, Finset.mem_singleton]
    rcases (abs_eq zero_le_one).mp h with hp | hn
    · left
      apply PiLp.ext
      intro i
      rw [Subsingleton.elim i 0]
      simp [e, EuclideanSpace.single, hp]
    · right
      apply PiLp.ext
      intro i
      rw [Subsingleton.elim i 0]
      simp [e, EuclideanSpace.single, hn]
  have estimate (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1)
      (x : EuclideanSpace ℝ (Fin 1)) (hx : ‖x‖ = 1) :=
    norm_bounds_of_spherical_net (k := 1) (by decide) (normSeminorm ℝ _)
      (fun _ h => norm_eq_zero.mp h) hδ hδ₁ (M := 1) (γ := 1 / 4) (by norm_num)
      (by norm_num) N hunit (fun y hy => ⟨y, hmem y hy, by simpa using hδ.le⟩)
      (fun y hy => by rw [coe_normSeminorm, hunit y hy]; norm_num) x hx
  constructor
  · convert estimate (1 / 4) (by norm_num) (by norm_num) e he using 2 <;> norm_num
  · convert estimate (1 / 2) (by norm_num) (by norm_num) (-e) (by simp [he]) using 2 <;>
      norm_num

end MathlibExt.Geometry.Convex
