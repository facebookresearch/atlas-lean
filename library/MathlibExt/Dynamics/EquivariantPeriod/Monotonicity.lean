/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquivariantPeriod.Density
public import MathlibExt.Dynamics.EquivariantPeriod.Integral
import MathlibExt.Dynamics.EquivariantPeriod.Comparison
import Mathlib.Tactic.Linarith

/-!
# Strict decrease of the period integral with amplitude

The inverse coordinate gives paired arguments with opposite scaled sine.
The pointwise estimate for those arguments implies an integral inequality
after integration by parts with the auxiliary weight.
-/

open Real

namespace MathlibExt.Dynamics.EquivariantPeriod

variable {a : ℝ}

private lemma comparisonTerm_lt (ha : 0 < a) (ha' : a < 1 / 2)
    (u : ℝ) (hu : 0 < u) : comparisonTerm a u < comparisonTerm a (-u) := by
  have h1 : a < 1 := by linarith only [ha']
  have hpow (x : ℝ) := Real.rpow_pos_of_pos (tau_pos a x) (1 - a)
  have hid (x : ℝ) := (div_eq_iff (hpow x).ne').mp (scale_tau ha h1 x)
  have hp : 0 < tau a u := by
    rw [hid u]
    exact mul_pos hu (hpow u)
  have hv' : tau a (-u) < 0 := by
    rw [hid (-u)]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu) (hpow (-u))
  have hv : -1 < tau a (-u) := by linarith only [tau_pos a (-u)]
  refine paired_lt ha ha' hp hv hv' ?_
  rw [scale_tau ha h1, scale_tau ha h1, neg_neg]

/-- At any positive integer frequency, increasing the positive amplitude
strictly shortens the time needed for a full turn. -/
public lemma turnTime_lt (ha : 0 < a) (ha' : a < 1 / 2) {k : ℕ} (hk : 0 < k)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    (∫ θ : ℝ in (0 : ℝ)..2 * π, density a (B * sin ((k : ℝ) * θ))) <
      ∫ θ : ℝ in (0 : ℝ)..2 * π, density a (A * sin ((k : ℝ) * θ)) := by
  have h1 : a < 1 := by linarith only [ha']
  exact periodIntegral_lt (sub_pos.mpr h1) hk (hasDerivAt_density ha h1)
    (continuous_densitySlope ha h1) (hasDerivAt_weight ha h1)
    (comparisonTerm_eq ha h1) (comparisonTerm_lt ha ha') hA hAB

end MathlibExt.Dynamics.EquivariantPeriod
