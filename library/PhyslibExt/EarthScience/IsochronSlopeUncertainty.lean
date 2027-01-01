/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isochron slope-uncertainty propagation with an explicit remainder

For decay constant `λ > 0`, slope `m > 0` and nonnegative slope
perturbation `δ ≥ 0`, the age change differs from the first-order
derivative term `δ / (λ * (1 + m))` by at most the explicit remainder
`δ ^ 2 / (2 * λ * (1 + m) ^ 2)`.

## i. Overview

The age `log (1 + m) / λ` is the isochron age of
`EarthScience.isochron_age_eq`, and `EarthScience.isochron_age_inverts_slope`
shows that it inverts an admissible slope `m > 0`. Set
`u = δ / (1 + m) ≥ 0`. Then
`log (1 + (m + δ)) - log (1 + m) = log (1 + u)`, and the claim reduces
to the quadratic Taylor bound `|log (1 + u) - u| ≤ u ^ 2 / 2`.
For `u ≥ 0` we have `u - u ^ 2 / 2 ≤ 2 * u / (u + 2) ≤ log (1 + u) ≤ u`.
The first inequality reduces to `u ^ 3 ≥ 0` after clearing denominators;
the other two are Mathlib bounds. Dividing the Taylor bound by `λ > 0`
gives the stated remainder.

## ii. Key results

- `EarthScience.isochron_age_slope_uncertainty`: the slope-uncertainty
  propagation bound with explicit remainder.

## iii. References

- `EarthScience.isochron_age_eq` in `PhyslibExt.EarthScience.Isochrons`
  and `EarthScience.isochron_age_inverts_slope` in
  `PhyslibExt.EarthScience.IsochronAgeInvertsSlope`: the isochron age
  `log (1 + m) / λ`.
- `Real.le_log_one_add_of_nonneg`, `Real.log_le_sub_one_of_pos` (Mathlib).
-/

@[expose] public section

namespace EarthScience

/-- Propagate slope uncertainty with an explicit derivative/remainder
model: for decay constant `λ > 0`, slope `m > 0` and nonnegative slope
perturbation `δ ≥ 0`, the age change differs from the first-order
derivative term `δ / (λ * (1 + m))` by at most the explicit remainder
`δ ^ 2 / (2 * λ * (1 + m) ^ 2)`. -/
lemma isochron_age_slope_uncertainty {lam m δ : ℝ} (hlam : 0 < lam)
    (hm : 0 < m) (hδ : 0 ≤ δ) :
    |(Real.log (1 + (m + δ)) / lam - Real.log (1 + m) / lam)
        - δ / (lam * (1 + m))|
      ≤ δ ^ 2 / (2 * lam * (1 + m) ^ 2) := by
  have hA : (0:ℝ) < 1 + m := by linarith
  have hAne : (1:ℝ) + m ≠ 0 := ne_of_gt hA
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  set A : ℝ := 1 + m with hAdef
  set u : ℝ := δ / A with hudef
  have hu : (0:ℝ) ≤ u := div_nonneg hδ (le_of_lt hA)
  have h1u : (0:ℝ) < 1 + u := by linarith
  have h1une : (1:ℝ) + u ≠ 0 := ne_of_gt h1u
  have hsplit : A + δ = A * (1 + u) := by
    rw [hudef]
    field_simp
  have hlog : Real.log (1 + (m + δ)) = Real.log A + Real.log (1 + u) := by
    have h1 : (1:ℝ) + (m + δ) = A + δ := by
      rw [hAdef]
      ring
    rw [h1, hsplit, Real.log_mul hAne h1une]
  have key : |Real.log (1 + u) - u| ≤ u ^ 2 / 2 := by
    refine abs_le.mpr ⟨le_sub_iff_add_le.mpr ?_, ?_⟩
    · refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu)
      rw [le_div_iff₀ (by positivity : 0 < u + 2)]
      linarith only [pow_nonneg hu 3]
    · linarith only [Real.log_le_sub_one_of_pos h1u, sq_nonneg u]
  have eu : δ / (lam * A) = u / lam := by
    rw [hudef]
    field_simp
  have e1 : (Real.log (1 + (m + δ)) / lam - Real.log A / lam) - δ / (lam * A)
      = (Real.log (1 + u) - u) / lam := by
    rw [hlog, eu]
    field_simp
    ring
  have e2 : δ ^ 2 / (2 * lam * A ^ 2) = (u ^ 2 / 2) / lam := by
    rw [hudef]
    field_simp
  rw [e1, abs_div, abs_of_pos hlam, e2]
  have hlaminv : (0:ℝ) ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
  have h2 := mul_le_mul_of_nonneg_right key hlaminv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h2

end EarthScience
