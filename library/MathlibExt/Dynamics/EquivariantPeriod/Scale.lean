/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coordinate for the period integral of an equivariant centre

For `0 < a < 1`, the map `t ↦ t / (1 + t) ^ (1 - a)` sends `(-1, ∞)`
bijectively onto the real line. In the coordinate `s = log (1 + t)` the map is
a difference of two exponentials with opposite rates. This gives existence
of a continuous inverse on the entire real line. Its derivative follows from
the original formula.
-/

noncomputable section

open Real

namespace MathlibExt.Dynamics.EquivariantPeriod

variable {a : ℝ}

/-- The scale after substituting `t = exp s - 1`. -/
@[expose] public def logScale (a s : ℝ) : ℝ :=
  exp (s * a) - exp (s * (a - 1))

private lemma logScale_strict (ha : 0 < a) (h1 : a < 1) :
    StrictMono (logScale a) := by
  intro s t hst
  exact sub_lt_sub (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hst ha))
    (exp_lt_exp.mpr (mul_lt_mul_of_neg_right hst (sub_neg.mpr h1)))

private lemma logScale_surj (ha : 0 < a) (h1 : a < 1) :
    Function.Surjective (logScale a) := by
  intro u
  let v := |u| + 1
  have hv : 1 ≤ v := le_add_of_nonneg_left (abs_nonneg _)
  have hl := Real.log_nonneg hv
  have hu : 0 < v := zero_lt_one.trans_le hv
  have hn : a - 1 < 0 := sub_neg.mpr h1
  have hc : Continuous (logScale a) := by unfold logScale; fun_prop
  refine intermediate_value_univ (log v / (a - 1)) (log v / a) hc ?_
  constructor
  · unfold logScale
    rw [div_mul_cancel₀ _ hn.ne, exp_log hu]
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos hl hn.le) ha.le)
    dsimp [v] at *
    linarith [neg_le_abs u]
  · unfold logScale
    rw [div_mul_cancel₀ _ ha.ne', exp_log hu]
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hl ha.le) hn.le)
    dsimp [v] at *
    linarith [le_abs_self u]

/-- Inverse of the scale on the interval `t > -1` when `0 < a < 1`. -/
@[expose] public def tau (a u : ℝ) : ℝ :=
  exp (Function.invFun (logScale a) u) - 1

private lemma logScale_eq {t : ℝ} (ht : 0 < 1 + t) :
    logScale a (log (1 + t)) = t / (1 + t) ^ (1 - a) := by
  rw [logScale, Real.rpow_def_of_pos ht]
  have h : exp (log (1 + t) * a) =
      (1 + t) * exp (log (1 + t) * (a - 1)) := by
    conv_lhs => rw [show log (1 + t) * a =
        log (1 + t) + log (1 + t) * (a - 1) by ring, exp_add, exp_log ht]
  rw [h, show log (1 + t) * (a - 1) = -(log (1 + t) * (1 - a)) by ring, exp_neg]
  ring

private lemma add_tau (a u : ℝ) :
    1 + tau a u = exp (Function.invFun (logScale a) u) := by
  unfold tau
  ring

/-- The inverse scale takes values strictly above minus one. -/
public lemma tau_pos (a u : ℝ) : 0 < 1 + tau a u := by
  rw [add_tau]
  exact exp_pos _

/-- The inverse recovers every argument in the domain of the scale. -/
public lemma tau_cancel (ha : 0 < a) (h1 : a < 1) {t : ℝ} (ht : 0 < 1 + t) :
    tau a (t / (1 + t) ^ (1 - a)) = t := by
  rw [← logScale_eq ht, tau, Function.leftInverse_invFun
    (logScale_strict ha h1).injective _, exp_log ht]
  ring

/-- Evaluating the scale at its inverse returns the given real number. -/
public lemma scale_tau (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    tau a u / (1 + tau a u) ^ (1 - a) = u := by
  rw [← logScale_eq (tau_pos a u), add_tau, log_exp]
  exact Function.rightInverse_invFun (logScale_surj ha h1) u

/-- The inverse scale is continuous on the real line. -/
public lemma continuous_tau (ha : 0 < a) (h1 : a < 1) : Continuous (tau a) := by
  have hs := logScale_strict ha h1
  have hi := Function.rightInverse_invFun (logScale_surj ha h1)
  have hmono : Monotone (Function.invFun (logScale a)) := by
    intro x y hxy
    apply hs.le_iff_le.mp
    rwa [hi x, hi y]
  have hsurj := (Function.leftInverse_invFun hs.injective).surjective
  exact (hmono.continuous_of_surjective hsurj).rexp.sub continuous_const

/-- Positive angular speed at every coordinate in the range of the inverse scale. -/
public lemma speed_pos (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    0 < 1 + a * tau a u := by
  linarith [mul_pos ha (tau_pos a u)]

private lemma hasDerivAt_scale {t : ℝ} (ht : 0 < 1 + t) (a : ℝ) :
    HasDerivAt (fun x : ℝ => x / (1 + x) ^ (1 - a))
      ((1 + a * t) / ((1 + t) * (1 + t) ^ (1 - a))) t := by
  have hp := Real.rpow_pos_of_pos ht (1 - a)
  have h : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
  convert (hasDerivAt_id' t).div (h.rpow_const (p := 1 - a) (Or.inl ht.ne')) hp.ne' using 1
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- Derivative of the inverse scale, with a positive denominator. -/
public lemma hasDerivAt_tau (ha : 0 < a) (h1 : a < 1) (u : ℝ) :
    HasDerivAt (tau a)
      ((1 + tau a u) * (1 + tau a u) ^ (1 - a) / (1 + a * tau a u)) u := by
  have ht := tau_pos a u
  have hv := speed_pos ha h1 u
  have hi := HasDerivAt.of_local_left_inverse (continuous_tau ha h1).continuousAt
    (hasDerivAt_scale ht a) (by positivity) (Filter.Eventually.of_forall (scale_tau ha h1))
  rwa [inv_div] at hi

end MathlibExt.Dynamics.EquivariantPeriod
