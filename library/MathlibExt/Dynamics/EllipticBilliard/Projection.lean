/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projections of the velocities of confocal ellipses

At a linked pair of parameters the two partial derivatives of the tangent equation
have opposite signs. Their absolute values are proportional to the speeds on the
caustic at the two parameters. Computing their product a second way gives the
projection of the table velocity onto the directed tangent of the caustic.
-/

@[expose] public section

open Real
open MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace MathlibExt.Dynamics.EllipticBilliard

/-- Speed of the eccentric-anomaly parametrization of the inner ellipse. -/
noncomputable def causticSpeed (A B t : ℝ) : ℝ :=
  Real.sqrt (A ^ 2 * sin t ^ 2 + B ^ 2 * cos t ^ 2)

/-- The squared speed in the eccentric anomaly is the sum of the squared
components of the velocity. -/
lemma causticSpeed_sq (A B t : ℝ) :
    causticSpeed A B t ^ 2 = A ^ 2 * sin t ^ 2 + B ^ 2 * cos t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- An ellipse with positive semiaxes has strictly positive speed at every anomaly. -/
lemma causticSpeed_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t : ℝ) :
    0 < causticSpeed A B t := by
  apply Real.sqrt_pos.2
  by_cases hs : sin t = 0
  · have hc : cos t ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq t
    rw [hc]
    positivity
  · positivity

private lemma slope_sq {p q t u : ℝ} (he : pairing p q t u = 1) :
    slope p q t u ^ 2 = (p ^ 2 - 1) * cos u ^ 2 + (q ^ 2 - 1) * sin u ^ 2 := by
  calc
    _ = (p ^ 2 * cos u ^ 2 + q ^ 2 * sin u ^ 2) * (sin t ^ 2 + cos t ^ 2) -
        pairing p q t u ^ 2 := by unfold slope pairing; ring
    _ = _ := by
      rw [he, sin_sq_add_cos_sq]
      linear_combination sin_sq_add_cos_sq u

private lemma slope_mul {p q t u : ℝ} (he : pairing p q t u = 1) :
    slope p q t u * -slope p q u t =
      q * (p ^ 2 - 1) * cos t * cos u + p * (q ^ 2 - 1) * sin t * sin u := by
  calc
    _ = p * q * (sin t ^ 2 + cos t ^ 2) * (sin u ^ 2 + cos u ^ 2) -
        pairing p q t u * pairing q p t u := by unfold slope pairing; ring
    _ = p * q * pairing p q t u - pairing q p t u := by
      rw [he, sin_sq_add_cos_sq, sin_sq_add_cos_sq]
      ring
    _ = _ := by unfold pairing; ring

/-- For a directed link between two strictly nested confocal ellipses with
positive semiaxes, the table and caustic velocities have scalar product equal to the
product of the two caustic speeds at the linked anomalies. -/
lemma Link.velocity_projection {a b A B t u : ℝ} (h : Link (a / A) (b / B) t u)
    (hA : 0 < A) (ha : A < a) (hB : 0 < B) (hb : B < b)
    (hc : a ^ 2 - A ^ 2 = b ^ 2 - B ^ 2) :
    a * A * sin t * sin u + b * B * cos t * cos u =
      causticSpeed A B t * causticSpeed A B u := by
  let d := (a ^ 2 - A ^ 2) / (A ^ 2 * B ^ 2)
  have hd : 0 < d := div_pos (by nlinarith) (by positivity)
  have hp : 1 < a / A := (one_lt_div hA).2 ha
  have hq : 1 < b / B := (one_lt_div hB).2 hb
  have hdA : (a / A) ^ 2 - 1 = d * B ^ 2 := by
    unfold d
    field_simp
  have hdB : (b / B) ^ 2 - 1 = d * A ^ 2 := by
    unfold d
    rw [hc]
    field_simp
  have he := h.2.2
  have he' : pairing (a / A) (b / B) u t = 1 := by
    rw [← he]
    unfold pairing
    ring
  have H : slope (a / A) (b / B) t u * -slope (a / A) (b / B) u t =
      d * (a * A * sin t * sin u + b * B * cos t * cos u) := by
    rw [slope_mul he, hdA, hdB]
    field_simp
    ring
  apply mul_left_cancel₀ hd.ne'
  rw [← H]
  apply (sq_eq_sq₀ (mul_pos (h.slope_pos hp hq) (neg_pos.2 (h.slope_neg hp hq))).le
    (mul_pos hd (mul_pos (causticSpeed_pos hA hB t) (causticSpeed_pos hA hB u))).le).mp
  rw [mul_pow, neg_sq, slope_sq he, slope_sq he', hdA, hdB, mul_pow, mul_pow,
    causticSpeed_sq, causticSpeed_sq]
  ring

end MathlibExt.Dynamics.EllipticBilliard
