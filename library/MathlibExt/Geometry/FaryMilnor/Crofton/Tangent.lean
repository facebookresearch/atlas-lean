/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs

/-!
# The unit tangent of a regular space curve

For a regular `C²` curve `r` in `ℝ³`, the unit tangent `T = ‖r'‖⁻¹ • r'` is differentiable with
`‖T'‖ = κ ‖r'‖`, where `κ` is the curvature. Together with the bound
`angle u w ≤ ‖u - w‖ + ‖u - w‖ ^ 3` for unit vectors, this bounds the angles between unit tangents
by the total curvature.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Real
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open WithLp

namespace MathlibExt.Geometry.FaryMilnor.Crofton

/-- **Unit tangent.** For a curve $r \colon \mathbb{R} \to \mathbb{R}^3$ and $t \in \mathbb{R}$,
the vector $r'(t) / \lVert r'(t) \rVert$ (which is $0$ when $r'(t) = 0$). -/
def unitTangent (r : ℝ → Space) (t : ℝ) : Space :=
  ‖deriv r t‖⁻¹ • deriv r t

/-- **Derivative of the unit tangent.** For a curve $r \colon \mathbb{R} \to \mathbb{R}^3$ and
$t \in \mathbb{R}$, the vector
$r''(t) / \lVert r'(t) \rVert - (\langle r'(t), r''(t) \rangle / \lVert r'(t) \rVert^3) \, r'(t)$.
It is the derivative of the unit tangent at $t$ when $r'$ is differentiable at $t$ and
$r'(t) \ne 0$ (`hasDerivAt_unitTangent`). -/
def unitTangentDeriv (r : ℝ → Space) (t : ℝ) : Space :=
  ‖deriv r t‖⁻¹ • deriv (deriv r) t -
    (inner ℝ (deriv r t) (deriv (deriv r) t) / ‖deriv r t‖ ^ 3) • deriv r t

/-- **The unit tangent is a unit vector.** For a curve $r$ and a time $t$ with $r'(t) \ne 0$, the
unit tangent $r'(t) / \lVert r'(t) \rVert$ has norm $1$. -/
theorem norm_unitTangent {r : ℝ → Space} {t : ℝ} (h : deriv r t ≠ 0) :
    ‖unitTangent r t‖ = 1 := by
  rw [unitTangent, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- **Lagrange's identity.** For vectors `u, w` of `ℝ³`,
`‖u × w‖² = ‖u‖² ‖w‖² - ⟪u, w⟫²`. -/
private theorem norm_crossProduct_sq (u w : Space) :
    ‖toLp 2 (crossProduct (ofLp u) (ofLp w))‖ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ u w ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, cross_apply, star_trivial]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Differentiating the unit tangent.** If the velocity $r'$ of a curve
$r \colon \mathbb{R} \to \mathbb{R}^3$ is differentiable at $t$ and $r'(t) \ne 0$, then the unit
tangent $T = r' / \lVert r' \rVert$ is differentiable at $t$ with
$T'(t) = r''(t) / \lVert r'(t) \rVert
- (\langle r'(t), r''(t) \rangle / \lVert r'(t) \rVert^3) \, r'(t)$. -/
theorem hasDerivAt_unitTangent {r : ℝ → Space} {t : ℝ} (hd : DifferentiableAt ℝ (deriv r) t)
    (h : deriv r t ≠ 0) : HasDerivAt (unitTangent r) (unitTangentDeriv r t) t := by
  set u := deriv r with hu
  have hn : ‖u t‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h1 : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * inner ℝ (u t) (deriv u t)) t :=
    hd.hasDerivAt.norm_sq
  have h2 : HasDerivAt (fun s ↦ √(‖u s‖ ^ 2))
      (2 * inner ℝ (u t) (deriv u t) / (2 * √(‖u t‖ ^ 2))) t :=
    h1.sqrt (by positivity)
  have h2' : HasDerivAt (fun s ↦ ‖u s‖) (inner ℝ (u t) (deriv u t) / ‖u t‖) t := by
    have e : (fun s ↦ √(‖u s‖ ^ 2)) = fun s ↦ ‖u s‖ := by
      funext s; exact Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at h2
    convert h2 using 1
    field_simp
  have h3 := (h2'.inv hn).smul hd.hasDerivAt
  refine h3.congr_deriv ?_
  simp only [unitTangentDeriv, ← hu, Pi.inv_apply, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- **Speed of the unit tangent.** For a curve $r$ and a time $t$ with $r'(t) \ne 0$, the vector
$r''(t) / \lVert r'(t) \rVert - (\langle r'(t), r''(t) \rangle / \lVert r'(t) \rVert^3) \, r'(t)$
has norm $\kappa(t) \lVert r'(t) \rVert$, the curvature times the speed. When $r'$ is differentiable
at $t$, this vector is the derivative of the unit tangent. Without that it need not be: for
$r(t) = (t, t \lvert t \rvert, 0)$ the unit tangent has no derivative at $0$. -/
theorem norm_unitTangentDeriv {r : ℝ → Space} {t : ℝ} (h : deriv r t ≠ 0) :
    ‖unitTangentDeriv r t‖ = curvature r t * ‖velocity r t‖ := by
  simp only [unitTangentDeriv]
  have hvel : velocity r = deriv r := rfl
  simp only [curvature, acceleration, hvel]
  set u := deriv r t
  set w := deriv (deriv r) t
  have hn : 0 < ‖u‖ := norm_pos_iff.2 h
  have hc := norm_crossProduct_sq u w
  set c := ‖toLp 2 (crossProduct (ofLp u) (ofLp w))‖
  have hc0 : 0 ≤ c := norm_nonneg _
  have hl : 0 ≤ c / ‖u‖ ^ 3 * ‖u‖ := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) hl two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm u w]
  rw [mul_pow, div_pow, hc]
  field_simp
  ring

open InnerProductGeometry in
/-- **Angle and chord.** For unit vectors $u, w \in \mathbb{R}^3$, the angle $\theta$ between
them satisfies $\theta \le \lVert u - w \rVert + \lVert u - w \rVert^3$. -/
theorem angle_le_chord_add_cube {u w : Space} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    InnerProductGeometry.angle u w ≤ ‖u - w‖ + ‖u - w‖ ^ 3 := by
  set θ := InnerProductGeometry.angle u w
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u w
  have hπ : θ ≤ π := InnerProductGeometry.angle_le_pi u w
  set x := θ / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hxπ : x ≤ π / 2 := by linarith
  set s := Real.sin x
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hchord : ‖u - w‖ = 2 * s := by
    have hl :=
      norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle u w
    rw [hu, hw] at hl
    have hθ : θ = 2 * x := by rw [hx]; ring
    have hcos : Real.cos θ = 1 - 2 * s ^ 2 := by
      rw [hθ, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq x
      linarith
    rw [hcos] at hl
    have hsq : ‖u - w‖ ^ 2 = (2 * s) ^ 2 := by nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  rw [hchord]
  have hjordan : 2 / π * x ≤ s := Real.mul_le_sin hx0 hxπ
  have hxs : x ≤ π / 2 * s := by
    have := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ this] at hjordan
    linarith
  have hcube : x - x ^ 3 / 6 ≤ s := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp [s, ← h]
    · exact (Real.sin_gt_sub_cube h).le
  have hx3 : x ^ 3 ≤ (π / 2 * s) ^ 3 := pow_le_pow_left₀ hx0 hxs 3
  have hπ4 : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have hp3 : (π / 2 * s) ^ 3 ≤ (2 * s) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hπ4 hs0) 3
  have : θ = 2 * x := by rw [hx]; ring
  rw [this]
  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * s) 3]

end MathlibExt.Geometry.FaryMilnor.Crofton
