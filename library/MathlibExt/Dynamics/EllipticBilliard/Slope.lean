/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slopes of a directed elliptic billiard half-step

The weighted pairing exceeds one on the diagonal. Expanding it in the angle
difference shows that its first partial derivative is positive and its second
partial derivative is negative at every directed half-step.
-/

open Real

namespace MathlibExt.Dynamics.EllipticBilliard

variable {p q t u : ℝ}

/-- The weighted pairing on the diagonal exceeds one for both ratios above one. -/
public lemma pairing_self_gt_one (hp : 1 < p) (hq : 1 < q) (t : ℝ) :
    1 < pairing p q t t := by
  have h : 1 < min p q := lt_min hp hq
  calc
    1 < min p q * (sin t ^ 2 + cos t ^ 2) := by
      rw [sin_sq_add_cos_sq, mul_one]
      exact h
    _ ≤ pairing p q t t := by
      unfold pairing
      linarith only [mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg (cos t)),
        mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg (sin t))]

/-- Expanding the second argument about a fixed phase gives the reversed slope. -/
public lemma pairing_add_right (p q t u d : ℝ) :
    pairing p q t (u + d) = pairing p q t u * cos d + slope p q u t * sin d := by
  unfold pairing slope
  rw [sin_add, cos_add]
  ring

/-- Expanding the first argument backwards gives the negative slope. -/
public lemma pairing_sub_left (p q t u d : ℝ) :
    pairing p q (t - d) u = pairing p q t u * cos d - slope p q t u * sin d := by
  unfold pairing slope
  rw [sin_sub, cos_sub]
  ring

private lemma pairing_swap (p q t u : ℝ) : pairing p q u t = pairing p q t u := by
  unfold pairing
  ring

/-- The first partial derivative is positive at a directed link with both ratios above one. -/
public lemma Link.slope_pos (h : Link p q t u) (hp : 1 < p) (hq : 1 < q) :
    0 < slope p q t u := by
  have hs : 0 < sin (u - t) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1) (by linarith only [h.2.1])
  have he := pairing_add_right p q u t (u - t)
  rw [show t + (u - t) = u by ring, pairing_swap p q t u, h.2.2, one_mul] at he
  by_contra! hn
  linarith only [he, pairing_self_gt_one hp hq u, cos_le_one (u - t),
    mul_nonpos_of_nonpos_of_nonneg hn hs.le]

/-- The second partial derivative is negative at a directed link with both ratios above one. -/
public lemma Link.slope_neg (h : Link p q t u) (hp : 1 < p) (hq : 1 < q) :
    slope p q u t < 0 := by
  have hs : 0 < sin (u - t) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1) (by linarith only [h.2.1])
  have he := pairing_sub_left p q u t (u - t)
  rw [sub_sub_cancel, pairing_swap p q t u, h.2.2, one_mul] at he
  by_contra! hn
  linarith only [he, pairing_self_gt_one hp hq t, cos_le_one (u - t), mul_nonneg hn hs.le]

end MathlibExt.Dynamics.EllipticBilliard
