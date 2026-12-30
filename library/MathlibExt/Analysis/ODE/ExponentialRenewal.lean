/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Exponential renewal identity

A continuous solution of `u' = q (v - u)` on nonnegative times, with constant `q`, continuous
input `v` and right derivatives, satisfies the exponential renewal identity.
-/

namespace MathlibExt.Analysis.ODE

open Set

/-- If `u` and `v` are continuous on `[0, ∞)` and the right derivative of `u` there is
`q * (v - u)`, then `u t` is its exponentially weighted initial value plus a convolution
with `v`. -/
public theorem renewal_of_deriv {u v : ℝ → ℝ} {q t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt u (q * (v s - u s)) (Ici s) s) :
    u 0 * Real.exp (-(q * t)) + q * ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * v (t - s) =
      u t := by
  let w := fun s => Real.exp (-(q * (t - s)))
  have hw : Continuous w := by unfold w; fun_prop
  have hdw (s : ℝ) : HasDerivAt w (w s * q) s := by
    have h := (((hasDerivAt_id' s).const_sub t).const_mul q).neg.exp
    simpa [w] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := w * u)
    (f' := fun s => q * (w s * v s)) ht
    (hw.continuousOn.mul (hu.mono Icc_subset_Ici_self)) (fun s hs => by
      convert ((hdw s).hasDerivWithinAt.mul ((hd s hs.1.le).mono Ioi_subset_Ici_self)) using 1
      ring) (ContinuousOn.intervalIntegrable_of_Icc ht
        (continuousOn_const.mul (hw.continuousOn.mul (hv.mono Icc_subset_Ici_self))))
  rw [intervalIntegral.integral_const_mul] at h
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun s => w s * v s) t
  simp only [w, sub_sub_cancel, sub_self, sub_zero] at hsub
  simp only [Pi.mul_apply, w, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at h
  rw [hsub, h]
  ring

end MathlibExt.Analysis.ODE
