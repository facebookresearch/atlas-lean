/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.FiniteCube
import Mathlib.Tactic.FieldSimp

/-! # Normalized one-site vectors

At a site with weight `a`, normalize the two coordinates `(1,a)`. The squared determinant
of two unit vectors bounds their correlation deficit; interchanging the two coordinates
changes the numerator of the determinant from `a-b` to `ab-1`.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- The normalized amplitude at one binary site with unnormalized coordinates `(1,a)`. -/
@[expose] noncomputable def siteUnit (a : ℝ) (b : Bool) : ℝ :=
  (if b then a else 1) / Real.sqrt (1 + a ^ 2)

/-- The squared coordinates of a normalized one-site vector sum to one. -/
theorem siteUnit_norm (a : ℝ) : siteUnit a true ^ 2 + siteUnit a false ^ 2 = 1 := by
  have h : 0 < 1 + a ^ 2 := by positivity
  simp [siteUnit, div_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- Both coordinates are nonnegative for nonnegative `a`. -/
theorem siteUnit_nonneg {a : ℝ} (ha : 0 ≤ a) (b : Bool) : 0 ≤ siteUnit a b := by
  cases b
  · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  · exact div_nonneg ha (Real.sqrt_nonneg _)

private theorem det_bound {u v x y : ℝ} (hu : u ^ 2 + v ^ 2 = 1) (hx : x ^ 2 + y ^ 2 = 1)
    (hc : 0 ≤ u * x + v * y) : 1 - (u * x + v * y) ≤ (u * y - v * x) ^ 2 := by
  have h : (u*x + v*y)^2 + (u*y - v*x)^2 = 1 := by
    calc _ = (u^2+v^2)*(x^2+y^2) := by ring
         _ = 1 := by rw [hu,hx,one_mul]
  have hc' : u*x+v*y ≤ 1 := by nlinarith [sq_nonneg (u*y - v*x)]
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')]

/-- For two nonnegative site weights, the one-site correlation deficit is bounded by the
squared difference of the weights, or by `(1-ab)²` if the second bit is toggled. -/
theorem siteUnit_deficit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (flip : Bool) :
    1 - (siteUnit a true * siteUnit b (!flip) + siteUnit a false * siteUnit b flip) ≤
      if flip then (1-a*b)^2 else (a-b)^2 := by
  have hu := siteUnit_norm a
  have hv : siteUnit b (!flip)^2 + siteUnit b flip^2 = 1 := by
    cases flip <;> simpa [add_comm] using siteUnit_norm b
  have h := det_bound hu hv (add_nonneg
    (mul_nonneg (siteUnit_nonneg ha _) (siteUnit_nonneg hb _))
    (mul_nonneg (siteUnit_nonneg ha _) (siteUnit_nonneg hb _)))
  let d := Real.sqrt (1+a^2) * Real.sqrt (1+b^2)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg a]))
    (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg b]))
  have shr (c : ℝ) : (c / d)^2 ≤ c^2 := by
    rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
  apply h.trans
  cases flip
  · change (_ - _)^2 ≤ (a-b)^2
    convert shr (a-b) using 2
    simp [siteUnit, d, div_eq_mul_inv]
    ring
  · change (_ - _)^2 ≤ (1-a*b)^2
    rw [← neg_sq (1-a*b)]
    convert shr (-(1-a*b)) using 2
    simp [siteUnit, d, div_eq_mul_inv]
    ring

end MathlibExt.GroupTheory.JuschenkoMonod
