/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EquivariantPeriod.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular time density for an equivariant centre

The reciprocal of the angular speed converts angular displacement into elapsed
time. An auxiliary weight has derivative `(1 - a) * u` times the derivative of
the reciprocal speed. This identity will allow integration by parts on a whole
turn without differentiating the phase of a solution in its initial condition.
-/

noncomputable section

namespace MathlibExt.Dynamics.EquivariantPeriod

/-- Time per unit angle at scaled sine `u`. -/
@[expose] public def density (a u : ℝ) : ℝ := 1 / (1 + a * tau a u)

/-- Weight introduced for the integral comparison. -/
@[expose] public def weight (a u : ℝ) : ℝ :=
  (1 + tau a u) ^ a / (1 + a * tau a u)

/-- The derivative of the time density in its second variable for `0 < a < 1`. -/
@[expose] public def densitySlope (a u : ℝ) : ℝ :=
  -a * (1 + tau a u) * (1 + tau a u) ^ (1 - a) / (1 + a * tau a u) ^ 3

/-- Derivative of `u ↦ u * weight a u` for `0 < a < 1`, in a form
that distinguishes opposite values of the scaled sine. -/
@[expose] public def comparisonTerm (a u : ℝ) : ℝ :=
  weight a u * (1 - a * (1 - a) * (tau a u / (1 + a * tau a u)) ^ 2)

variable {a : ℝ}

private lemma pow_split (a u : ℝ) :
    (1 + tau a u) ^ a = (1 + tau a u) / (1 + tau a u) ^ (1 - a) := by
  have ht := tau_pos a u
  rw [eq_div_iff (Real.rpow_pos_of_pos ht (1 - a)).ne', ← Real.rpow_add ht,
    show a + (1 - a) = 1 by ring, Real.rpow_one]

/-- The time density is differentiable on the whole real line for `0 < a < 1`. -/
public lemma hasDerivAt_density (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    HasDerivAt (density a) (densitySlope a u) u := by
  have ht := hasDerivAt_tau ha h1 u
  have hd := speed_pos ha h1 u
  unfold density densitySlope
  convert (hasDerivAt_const u (1 : ℝ)).div ((ht.const_mul a).const_add 1) hd.ne' using 1
  field_simp
  ring

/-- Continuity of the derivative of the time density for `0 < a < 1`. -/
public lemma continuous_densitySlope (ha : 0 < a) (h1 : a < 1) :
    Continuous (densitySlope a) := by
  have ht := continuous_tau ha h1
  have hs : Continuous (fun u => 1 + tau a u) := continuous_const.add ht
  have hp : Continuous (fun u => (1 + tau a u) ^ (1 - a)) :=
    hs.rpow_const fun u => Or.inl (tau_pos a u).ne'
  exact ((continuous_const.mul hs).mul hp).div
    ((continuous_const.add (continuous_const.mul ht)).pow 3)
    (fun u => pow_ne_zero 3 (speed_pos ha h1 u).ne')

/-- Derivative identity linking the auxiliary weight to the time density. -/
public lemma hasDerivAt_weight (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    HasDerivAt (weight a) ((1 - a) * u * densitySlope a u) u := by
  have ht := hasDerivAt_tau ha h1 u
  have hd := speed_pos ha h1 u
  have ht₀ := tau_pos a u
  have hp := Real.rpow_pos_of_pos ht₀ (1 - a)
  have he := scale_tau ha h1 u
  unfold weight densitySlope
  convert ((ht.const_add 1).rpow_const (p := a) (Or.inl ht₀.ne')).div
    ((ht.const_mul a).const_add 1) hd.ne' using 1
  rw [Real.rpow_sub_one ht₀.ne', pow_split]
  generalize htau : tau a u = t at hd ht₀ hp he ⊢
  rw [← he]
  field_simp [hd.ne', hp.ne', ht₀.ne']
  ring

/-- Express the comparison term through the derivative of the time density. -/
public lemma comparisonTerm_eq (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    comparisonTerm a u = weight a u + u * ((1 - a) * u * densitySlope a u) := by
  have hd := speed_pos ha h1 u
  have hp := Real.rpow_pos_of_pos (tau_pos a u) (1 - a)
  have he := scale_tau ha h1 u
  unfold comparisonTerm weight densitySlope
  rw [pow_split]
  generalize htau : tau a u = t at hd hp he ⊢
  rw [← he]
  generalize 1 + a * t = d at hd ⊢
  generalize (1 + t) ^ (1 - a) = p at hp ⊢
  field_simp [hd.ne', hp.ne']
  ring

end MathlibExt.Dynamics.EquivariantPeriod
