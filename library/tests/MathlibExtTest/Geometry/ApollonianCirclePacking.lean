/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.ApollonianCirclePacking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Kontorovich–Oh circle-counting theorem

The counting theorem is used in two ways: it gives the growth ratio `N_P(2T) / N_P(T) → 2^α` for
every bounded packing, and it is applied to a concrete packing whose bounding circle is the last
circle of the configuration (radius `6`, enclosing circles of radii `3`, `3` and `2`).
-/

namespace MathlibExtTest.Geometry.ApollonianCirclePacking

open Filter Topology MathlibExt.Geometry.Euclidean.ApollonianCirclePacking
open MathlibExt.Geometry.ApollonianCirclePackingWanted

/-- Doubling the curvature bound multiplies the count by `2 ^ α` in the limit. -/
private theorem tendsto_ratio (C₀ : Fin 4 → PlaneCircle) (hC₀ : IsDescartesConfiguration C₀)
    (e : Fin 4)
    (he : ∀ j, j ≠ e → dist (C₀ e).center (C₀ j).center = (C₀ e).radius - (C₀ j).radius) :
    Tendsto (fun T : ℝ => (circleCount C₀ (2 * T) : ℝ) / circleCount C₀ T) atTop
      (𝓝 (2 ^ (dimH (residualSet C₀)).toReal)) := by
  obtain ⟨c, hc, h⟩ := kontorovich_oh_circle_count C₀ hC₀ e he
  have h2 := (h.comp (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))).div h hc.ne'
  have h3 := h2.mul_const ((2 : ℝ) ^ (dimH (residualSet C₀)).toReal)
  rw [div_self hc.ne', one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h4 : 0 < T ^ (dimH (residualSet C₀)).toReal := Real.rpow_pos_of_pos hT _
  have h5 : (0 : ℝ) < 2 ^ (dimH (residualSet C₀)).toReal := Real.rpow_pos_of_pos two_pos _
  simp only [Function.comp_apply, id_eq, Pi.div_apply]
  rw [Real.mul_rpow two_pos.le hT.le]
  field_simp

/-- Two circles of radius `3` and one of radius `2` inside the circle of radius `6`. -/
private noncomputable def K : Fin 4 → PlaneCircle :=
  ![⟨⟨⟨0, 3⟩, 3⟩, by norm_num⟩, ⟨⟨⟨0, -3⟩, 3⟩, by norm_num⟩, ⟨⟨⟨-4, 0⟩, 2⟩, by norm_num⟩,
    ⟨⟨⟨0, 0⟩, 6⟩, by norm_num⟩]

private noncomputable def pt : Fin 4 → Fin 4 → ℂ :=
  ![![0, ⟨0, 0⟩, ⟨-12 / 5, 6 / 5⟩, ⟨0, 6⟩], ![⟨0, 0⟩, 0, ⟨-12 / 5, -6 / 5⟩, ⟨0, -6⟩],
    ![⟨-12 / 5, 6 / 5⟩, ⟨-12 / 5, -6 / 5⟩, 0, ⟨-6, 0⟩], ![⟨0, 6⟩, ⟨0, -6⟩, ⟨-6, 0⟩, 0]]

private theorem mem_circle (C : PlaneCircle) (z : ℂ) : z ∈ (C.toSphere : Set ℂ) ↔
    (z.re - C.center.re) ^ 2 + (z.im - C.center.im) ^ 2 = C.radius ^ 2 := by
  rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, Complex.dist_eq_re_im,
    Real.sqrt_eq_iff_eq_sq (by positivity) C.radius_pos.le]

/-- Two circles both containing `p` are tangent at `p` if their pencil contains the point circle
at `p`. -/
private theorem tangent_of_pencil {C D : PlaneCircle} {p : ℂ} (a b : ℝ)
    (h : ∀ x y : ℝ, (x - p.re) ^ 2 + (y - p.im) ^ 2
      = a * ((x - C.center.re) ^ 2 + (y - C.center.im) ^ 2 - C.radius ^ 2)
        + b * ((x - D.center.re) ^ 2 + (y - D.center.im) ^ 2 - D.radius ^ 2))
    (hC : (p.re - C.center.re) ^ 2 + (p.im - C.center.im) ^ 2 = C.radius ^ 2)
    (hD : (p.re - D.center.re) ^ 2 + (p.im - D.center.im) ^ 2 = D.radius ^ 2) :
    TangentAt C D p := by
  ext z
  rw [Set.mem_inter_iff, mem_circle, mem_circle, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h z.re z.im
    rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at h3
    have h4 := sq_nonneg (z.re - p.re)
    have h5 := sq_nonneg (z.im - p.im)
    refine Complex.ext (sub_eq_zero.1 ?_) (sub_eq_zero.1 ?_)
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · rintro rfl
    exact ⟨hC, hD⟩

private theorem K_tangent {i j : Fin 4} (hij : i < j) : TangentAt (K i) (K j) (pt i j) := by
  have h : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    revert i j
    decide
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine tangent_of_pencil (1 / 2) (1 / 2) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring
  · refine tangent_of_pencil (2 / 5) (3 / 5) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring
  · refine tangent_of_pencil (2 / 5) (3 / 5) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring
  · refine tangent_of_pencil 2 (-1) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring
  · refine tangent_of_pencil 2 (-1) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring
  · refine tangent_of_pencil (3 / 2) (-1 / 2) (fun x y => ?_) ?_ ?_ <;> norm_num [K, pt]
    ring

private theorem pt_symm (i j : Fin 4) : pt i j = pt j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem K_descartes : IsDescartesConfiguration K := by
  refine ⟨fun i j hij => ?_, pt, fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
  · have h1 := congrArg (fun C : PlaneCircle => C.center.re) hij
    have h2 := congrArg (fun C : PlaneCircle => C.center.im) hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (norm_num [K] at h1; done)
      | (norm_num [K] at h2)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact K_tangent h
    · rw [pt_symm]
      exact (K_tangent h).symm
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;>
      simp [pt, Complex.ext_iff] <;> norm_num

private theorem K_bounding (j : Fin 4) (hj : j ≠ 3) :
    dist (K 3).center (K j).center = (K 3).radius - (K j).radius := by
  rw [Complex.dist_eq_re_im, Real.sqrt_eq_iff_eq_sq (by positivity) (by
    fin_cases j <;> simp [K] <;> norm_num)]
  fin_cases j <;> simp at hj <;> simp [K] <;> norm_num

-- The theorem on the concrete packing.
example : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun T : ℝ => (circleCount K T : ℝ) / T ^ (dimH (residualSet K)).toReal) atTop (𝓝 c) :=
  kontorovich_oh_circle_count K K_descartes 3 K_bounding

-- The growth ratio of the concrete packing.
example : Tendsto (fun T : ℝ => (circleCount K (2 * T) : ℝ) / circleCount K T) atTop
    (𝓝 (2 ^ (dimH (residualSet K)).toReal)) :=
  tendsto_ratio K K_descartes 3 K_bounding

end MathlibExtTest.Geometry.ApollonianCirclePacking
