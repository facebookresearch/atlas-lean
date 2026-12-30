/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The apex angle of an isosceles triangle

Let `A`, `B` and `S` be points of an affine space over a real inner product space, with
`dist S A = dist S B`, and let `M` be the midpoint of `A` and `B`. When `A ≠ B`, `M` is the foot of
the perpendicular from `S` to the line `AB`, so `S`, `M` and `A` form a right triangle with legs
`b = dist A B / 2` and `d = dist S M`. Computing the cosine of the angle at `S` gives
`∠ A S B = 2 * arctan (b / d)` whenever `d > 0`; the case `A = B` is included.

## Main results

* `EuclideanGeometry.angle_eq_two_mul_arctan_of_dist_eq`: if `dist A B = 2 * b`,
  `dist S A = dist S B` and `dist S (midpoint ℝ A B) = d` with `d > 0`, then
  `∠ A S B = 2 * arctan (b / d)`.
-/

namespace EuclideanGeometry

open Real

/-- **Apex angle of an isosceles triangle as twice an arctangent**

Let $P$ be an affine space over a real inner product space $V$ of any dimension, with the distance
$|XY| = \lVert X - Y \rVert$. Let $A, B, S \in P$ and $b, d \in \mathbb{R}$ with $|AB| = 2b$,
$|SA| = |SB|$ and $|SM| = d > 0$, where $M$ is the midpoint of $A$ and $B$. Then the unoriented
angle $\angle ASB \in [0, \pi]$ at $S$, between the vectors from $S$ to $A$ and from $S$ to $B$,
is $\angle ASB = 2\arctan(b/d)$. The case $b = 0$, where $A = B$ and the angle is $0$, is included.

Source: derived here. -/
public theorem angle_eq_two_mul_arctan_of_dist_eq {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {b d : ℝ} (hd : 0 < d)
    {A B S : P} (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    ∠ A S B = 2 * arctan (b / d) := by
  have hb : 0 ≤ b := by
    have := dist_nonneg (x := A) (y := B)
    linarith
  set M := midpoint ℝ A B with hM
  set u : V := A -ᵥ M with hu
  set w : V := S -ᵥ M with hw
  have huB : B -ᵥ M = -u := by
    rw [hu, hM, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
  have hnu : ‖u‖ = b := by
    rw [hu, hM, left_vsub_midpoint, norm_smul, ← dist_eq_norm_vsub V, hAB, invOf_eq_inv]
    norm_num
    ring
  have hnw : ‖w‖ = d := by
    rw [hw, ← dist_eq_norm_vsub V, hSM]
  have hAS : A -ᵥ S = u - w := by
    rw [hu, hw, vsub_sub_vsub_cancel_right]
  have hBS : B -ᵥ S = -u - w := by
    rw [← huB, hw, vsub_sub_vsub_cancel_right]
  have hperp : inner ℝ u w = 0 := by
    have h₁ : dist S A ^ 2 = dist S B ^ 2 := by rw [hS]
    rw [dist_comm S A, dist_comm S B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hAS, hBS,
      norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left] at h₁
    linarith
  have hA : ‖u - w‖ ^ 2 = b ^ 2 + d ^ 2 := by
    rw [norm_sub_sq_real, hperp, hnu, hnw]
    ring
  have hB : ‖-u - w‖ ^ 2 = b ^ 2 + d ^ 2 := by
    rw [norm_sub_sq_real, norm_neg, inner_neg_left, hperp, hnu, hnw]
    ring
  have hinner : inner ℝ (u - w) (-u - w) = d ^ 2 - b ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu, hnw]
    linarith [real_inner_comm u w]
  have hprod : ‖u - w‖ * ‖-u - w‖ = b ^ 2 + d ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (u - w)), ← Real.sqrt_sq (norm_nonneg (-u - w)), hA, hB,
      Real.mul_self_sqrt (by positivity)]
  have hθ₀ : 0 ≤ 2 * arctan (b / d) := by
    have := arctan_nonneg.2 (div_nonneg hb hd.le)
    linarith
  have hθπ : 2 * arctan (b / d) ≤ π := by
    have := arctan_lt_pi_div_two (b / d)
    linarith
  have hcos : cos (2 * arctan (b / d)) = (d ^ 2 - b ^ 2) / (b ^ 2 + d ^ 2) := by
    rw [cos_two_mul, cos_arctan, div_pow, one_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [hAS, hBS, hinner, hprod, ← hcos, arccos_cos hθ₀ hθπ]

end EuclideanGeometry
