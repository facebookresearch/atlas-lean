/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # A finite lifespan bound for a superlinear differential inequality -/

@[expose] public section

open Set

namespace Real

/-- If `a ≤ b`, `c > 0`, `q > 1`, and `y` is continuous and strictly positive on `[a,b]`,
with derivative `v` on `(a,b)` satisfying `c * y^q ≤ v`, then the duration `b - a` is
strictly less than `y(a)^(1-q) / (c*(q-1))`. Continuity includes the right endpoint;
no boundedness or continuation assumption is made beyond it.

Sources: derived here by separation of variables; for the quadratic comparison see
Parshad et al., *Large and small data blow-up solutions in the Trojan Y chromosome model*,
§§2–3, https://arxiv.org/abs/1907.06079. -/
theorem sub_lt_of_mul_rpow_le_deriv {y v : ℝ → ℝ} {a b c q : ℝ} (hab : a ≤ b)
    (hc : 0 < c) (hq : 1 < q) (hcont : ContinuousOn y (Icc a b))
    (hy : ∀ t ∈ Icc a b, 0 < y t) (hd : ∀ t ∈ Ioo a b, HasDerivAt y (v t) t)
    (hineq : ∀ t ∈ Ioo a b, c * y t ^ q ≤ v t) :
    b - a < y a ^ (1 - q) / (c * (q - 1)) := by
  let z := fun t => y t ^ (1 - q)
  have hz : ContinuousOn z (Icc a b) := hcont.rpow_const fun t ht => Or.inl (hy t ht).ne'
  have dz := fun t (ht : t ∈ Ioo a b) => (hd t ht).rpow_const
    (p := 1 - q) (Or.inl (hy t (Ioo_subset_Icc_self ht)).ne')
  have hdec : ∀ t ∈ Ioo a b, deriv z t ≤ -(c * (q - 1)) := by
    intro t ht
    have hp := hy t (Ioo_subset_Icc_self ht)
    have he : 1 - q - 1 = -q := by ring
    rw [show deriv z t = _ from (dz t ht).deriv, he, Real.rpow_neg hp.le]
    have h := mul_le_mul_of_nonneg_right (hineq t ht)
      (inv_nonneg.mpr (Real.rpow_pos_of_pos hp q).le)
    rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp q).ne', mul_one] at h
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hq.le)]
  have hs := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hz
    (by rw [interior_Icc]; exact fun t ht => (dz t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; exact hdec) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have hend : 0 < z b := Real.rpow_pos_of_pos (hy b ⟨hab, le_rfl⟩) _
  change z b - y a ^ (1 - q) ≤ _ at hs
  apply (lt_div_iff₀ (mul_pos hc (sub_pos.mpr hq))).mpr
  linarith only [hs, hend]

end Real
