/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-! # Distance from a symmetric parallax baseline -/

@[expose] public section

namespace WantedExt.Physics

open Real EuclideanGeometry

/-- Two observers at `A` and `B` in Euclidean space, with baseline length `dist A B = 2 * b`,
`b > 0`, see the same stationary point source `S` in the perpendicular-bisector geometry:
`dist S A = dist S B`, at distance `d > 0` from the midpoint `midpoint ℝ A B` of the baseline. The
parallax angle `p` is half the angle between the two lines of sight, `p = ∠ A S B / 2`, in
radians. Then `0 < p < π / 2`, `p = arctan (b / d)` and `d = b / tan p`. The full angular
displacement is `∠ A S B = 2 * p`, not `p`.

The baseline and the distance are in the same unit: with the baseline in astronomical units the
formula returns a distance in astronomical units. This is a Euclidean model with a stationary
source and a known baseline, not an estimator for noisy fitted parallaxes, and `tan p` is not
replaced by `p`.

Source: [A. Fraknoi, D. Morrison and S. Wolff, *Astronomy 2e* (OpenStax, 2022), §19.2,
Fig. 19.6][fraknoi2022astronomy2e] gives the stellar parallax convention (half the angular
displacement seen from opposite ends of the baseline); the exact symmetric tangent and
arctangent identities are derived here. -/
public theorem parallax_distance {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (A B S : EuclideanSpace ℝ (Fin 3)) (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = arctan (b / d) ∧ d = b / tan p := by
  intro p
  let M : EuclideanSpace ℝ (Fin 3) := midpoint ℝ A B
  let u : EuclideanSpace ℝ (Fin 3) := M -ᵥ S
  let v : EuclideanSpace ℝ (Fin 3) := A -ᵥ M
  have hu_norm : ‖u‖ = d := by
    have := hSM
    rwa [dist_comm, dist_eq_norm_vsub] at this
  have hAB_v : A -ᵥ B = (2 : ℝ) • v := by
    have hM : B -ᵥ M = -v := by
      rw [show B -ᵥ M = -(M -ᵥ B) from (neg_vsub_eq_vsub_rev M B).symm,
        show M -ᵥ B = A -ᵥ M from by
          rw [show M = midpoint ℝ A B from rfl, midpoint_vsub_right, left_vsub_midpoint]]
    calc A -ᵥ B = (A -ᵥ M) - (B -ᵥ M) := (vsub_sub_vsub_cancel_right A B M).symm
      _ = v - (-v) := by rw [hM]
      _ = (2 : ℝ) • v := by rw [sub_neg_eq_add, two_smul]
  have hv_norm : ‖v‖ = b := by
    have h1 : ‖(2 : ℝ) • v‖ = 2 * b := by
      rwa [← hAB_v, ← dist_eq_norm_vsub]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith
  have hAS : A -ᵥ S = u + v := by
    calc A -ᵥ S = (A -ᵥ M) + (M -ᵥ S) := (vsub_add_vsub_cancel A M S).symm
      _ = u + v := add_comm v u
  have hBS : B -ᵥ S = u - v := by
    have hBM : B -ᵥ M = -v := by
      rw [show B -ᵥ M = -(M -ᵥ B) from (neg_vsub_eq_vsub_rev M B).symm,
        show M -ᵥ B = A -ᵥ M from by
          rw [show M = midpoint ℝ A B from rfl, midpoint_vsub_right, left_vsub_midpoint]]
    calc B -ᵥ S = (B -ᵥ M) + (M -ᵥ S) := (vsub_add_vsub_cancel B M S).symm
      _ = -v + u := by rw [hBM]
      _ = u - v := by rw [add_comm, sub_eq_add_neg]
  have horth : inner ℝ u v = 0 := by
    have hsq : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [← hAS, ← hBS, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm A S,
        dist_comm B S, hS]
    rw [norm_add_sq_real, norm_sub_sq_real] at hsq
    linarith
  have hAS_sq : ‖u + v‖ ^ 2 = d ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, horth, hu_norm, hv_norm]; ring
  have hBS_sq : ‖u - v‖ ^ 2 = d ^ 2 + b ^ 2 := by
    rw [norm_sub_sq_real, horth, hu_norm, hv_norm]; ring
  have hden_pos : 0 < d ^ 2 + b ^ 2 := by positivity
  have hinner_ab : inner ℝ (u + v) (u - v) = d ^ 2 - b ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu_norm, hv_norm, horth, real_inner_comm u v, horth]
    ring
  have hcos_angle : cos (∠ A S B) = (d ^ 2 - b ^ 2) / (d ^ 2 + b ^ 2) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hAS, hBS, hinner_ab]
    have hprod : ‖u + v‖ * ‖u - v‖ = d ^ 2 + b ^ 2 := by
      have h1 : ‖u + v‖ = Real.sqrt (d ^ 2 + b ^ 2) := by
        rw [← hAS_sq, Real.sqrt_sq (norm_nonneg _)]
      have h2 : ‖u - v‖ = Real.sqrt (d ^ 2 + b ^ 2) := by
        rw [← hBS_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [h1, h2, Real.mul_self_sqrt hden_pos.le]
    rw [hprod]
  let θ : ℝ := arctan (b / d)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (div_pos hb hd)
  have hθ_lt : θ < π / 2 := Real.arctan_lt_pi_div_two (b / d)
  have hcos_2θ : cos (2 * θ) = (d ^ 2 - b ^ 2) / (d ^ 2 + b ^ 2) := by
    have hsq : cos θ ^ 2 = d ^ 2 / (d ^ 2 + b ^ 2) := by
      rw [Real.cos_sq_arctan]
      field_simp [hd.ne', hden_pos.ne']
    rw [Real.cos_two_mul, hsq]
    field_simp [hden_pos.ne']
    ring
  have hangle_eq : ∠ A S B = 2 * θ :=
    Real.strictAntiOn_cos.injOn
      ⟨EuclideanGeometry.angle_nonneg A S B, EuclideanGeometry.angle_le_pi A S B⟩
      ⟨by linarith, by linarith⟩
      (hcos_angle.trans hcos_2θ.symm)
  have hp_eq : p = θ := by
    change ∠ A S B / 2 = θ
    rw [hangle_eq]
    ring
  refine ⟨by linarith, by linarith, hp_eq, ?_⟩
  rw [hp_eq, Real.tan_arctan]
  field_simp [hb.ne', hd.ne']

end WantedExt.Physics
