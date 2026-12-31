/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dissipation bounds during a spin–orbit passage

Bounds on energy loss control motion near the spin–orbit separatrix.

## i. Overview

In the dimensionless variables x = γ + π/2 and τ = ωt, the drag coefficient
is b and the constant opposing torque is bq. On the unperturbed upper
separatrix, the velocity is sin x for 0 ≤ x ≤ π. We bound the energy loss
using comparison functions of the angle. The lower estimate survives
reversals, while the upper estimate applies to one monotone arc at a time.

## ii. Key results

* `EarthScience.SpinOrbit.Flow.loss_lower` controls the loss in either direction.
* `EarthScience.SpinOrbit.Flow.loss_upper` controls the loss along a monotone arc.

## iii. Table of contents

* A. Dimensionless equation
* B. Lower estimate from a truncated sine
* C. Upper estimate on a monotone arc

## iv. References

* ATLAS, *Goldreich–Peale spin–orbit resonance capture probability theorem*,
  the averaged equation and the one-passage sampling interval.
-/

namespace EarthScience.SpinOrbit

open Real Set

/-! ## A. Dimensionless equation -/

/-- A solution of the damped equation in dimensionless time. -/
public structure Flow (q b : ℝ) (x v : ℝ → ℝ) : Prop where
  /-- Ratio of the constant torque to the drag torque at the resonance width. -/
  hq : 0 < q
  /-- Dimensionless drag coefficient. -/
  hb : 0 < b
  /-- Scaled angular velocity. -/
  dx : ∀ t, HasDerivAt x (v t) t
  /-- Gravitational and tidal acceleration. -/
  dv : ∀ t, HasDerivAt v (sin (x t) * cos (x t) - b * q - b * v t) t

/-- The tilted energy relative to the incoming section at zero velocity. -/
@[expose] public noncomputable def level (q b : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (v t ^ 2 - sin (x t) ^ 2) / 2 + b * q * x t

variable {q b r s t : ℝ} {x v : ℝ → ℝ}

/-- The angle is continuous on the full time axis. -/
public lemma Flow.angle (h : Flow q b x v) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h.dx t).continuousAt

/-- The velocity is continuous on the full time axis. -/
public lemma Flow.speed (h : Flow q b x v) : Continuous v :=
  continuous_iff_continuousAt.mpr fun t => (h.dv t).continuousAt

/-- Dissipation of the dimensionless tilted energy. -/
public lemma Flow.dlevel (h : Flow q b x v) (t : ℝ) :
    HasDerivAt (level q b x v) (-b * v t ^ 2) t := by
  have hd := (((h.dv t).pow 2).fun_sub ((h.dx t).sin.pow 2)).div_const 2
  refine (hd.fun_add ((h.dx t).const_mul (b * q))).congr_deriv ?_
  ring

/-- Dimensionless energy is nonincreasing. -/
public lemma Flow.decrease (h : Flow q b x v) : Antitone (level q b x v) := by
  exact antitone_of_hasDerivAt_nonpos h.dlevel
    (fun t => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.hb.le) (sq_nonneg _))

/-- A sign test for a derivative along a closed time interval. -/
public lemma nondecreasing_between {f g : ℝ → ℝ} (hst : s ≤ t)
    (hd : ∀ u, HasDerivAt f (g u) u) (hg : ∀ u ∈ Icc s t, 0 ≤ g u) : f s ≤ f t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) hc.continuousOn
    (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hg u (interior_subset hu))
  exact hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- The corresponding test for a nonpositive derivative. -/
public lemma nonincreasing_between {f g : ℝ → ℝ} (hst : s ≤ t)
    (hd : ∀ u, HasDerivAt f (g u) u) (hg : ∀ u ∈ Icc s t, g u ≤ 0) : f t ≤ f s := by
  have he := nondecreasing_between (f := -f) (g := -g) hst (fun u => (hd u).neg)
    (fun u hu => neg_nonneg.mpr (hg u hu))
  exact neg_le_neg_iff.mp he

/-! ## B. Lower estimate from a truncated sine -/

/-- The integral of $\max(\sin z-r,0)$ from $0$ to $y$. -/
@[expose] public noncomputable def lowerAction (r y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, max (sin z - r) 0

private lemma lower_deriv (r y : ℝ) :
    HasDerivAt (lowerAction r) (max (sin y - r) 0) y := by
  have hc : Continuous (fun z => max (sin z - r) 0) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The primitive vanishes at the incoming section. -/
@[simp] public lemma lowerAction_zero (r : ℝ) : lowerAction r 0 = 0 := by
  simp [lowerAction]

/-- For $y\ge 0$, the truncated integral is at least $1-\cos y-ry$. -/
public lemma lowerAction_bound (r : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    1 - cos y - r * y ≤ lowerAction r y := by
  have hd (z : ℝ) := ((lower_deriv r z).fun_add (hasDerivAt_cos z)).fun_add
    ((hasDerivAt_id' z).const_mul r)
  have hm := nondecreasing_between hy hd
    (fun z _ => by linarith [le_max_left (sin z - r) 0])
  simp only [lowerAction_zero, cos_zero, mul_zero] at hm
  linarith

-- The endpoint energy controls every earlier speed, regardless of direction.
private lemma speed_lower (h : Flow q b x v) (hr : 0 ≤ r) (hb : 2 * b * q * π ≤ r ^ 2)
    (hx : x t ≤ π) (he : 0 ≤ level q b x v t) :
    max (sin (x t) - r) 0 ≤ |v t| := by
  have hq := h.hq
  have hp := h.hb
  unfold level at he
  have hs := mul_le_mul_of_nonneg_left hx (show 0 ≤ b * q by positivity)
  apply max_le _ (abs_nonneg _)
  by_contra! hlt
  nlinarith [sq_abs (v t), abs_nonneg (v t), mul_nonneg (abs_nonneg (v t)) hr]

/-- Given `Flow q b x v` and $s\le t$, suppose $r\ge 0$, $2bq\pi\le r^2$,
$x\le\pi$ on $[s,t]$ and the final tilted energy is nonnegative. For either sign
$\sigma=\pm1$, the energy loss is at least $b\sigma$ times the change in `lowerAction r`
along the arc. -/
public lemma Flow.loss_lower (h : Flow q b x v) (hr : 0 ≤ r)
    (hb : 2 * b * q * π ≤ r ^ 2) (hst : s ≤ t) (hx : ∀ u ∈ Icc s t, x u ≤ π)
    (he : 0 ≤ level q b x v t) (σ : ℝ) (hσ : |σ| = 1) :
    level q b x v t + b * σ * lowerAction r (x t) ≤
      level q b x v s + b * σ * lowerAction r (x s) := by
  have hd (u : ℝ) := (h.dlevel u).fun_add
    (((lower_deriv r (x u)).comp u (h.dx u)).const_mul (b * σ))
  apply nonincreasing_between hst hd
  intro u hu
  have hs := speed_lower h hr hb (hx u hu) (he.trans (h.decrease hu.2))
  have hprod : σ * (max (sin (x u) - r) 0 * v u) ≤ v u ^ 2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (le_max_right _ _)]
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right hs (abs_nonneg (v u))
  linarith only [mul_le_mul_of_nonneg_left hprod h.hb.le]

/-! ## C. Upper estimate on a monotone arc -/

/-- The primitive of $\sin y+r$ that vanishes at zero. -/
@[expose] public noncomputable def upperAction (r y : ℝ) : ℝ := 1 - cos y + r * y

private lemma upper_deriv (r y : ℝ) : HasDerivAt (upperAction r) (sin y + r) y := by
  refine (((hasDerivAt_cos y).const_sub 1).fun_add
    ((hasDerivAt_id' y).const_mul r)).congr_deriv ?_
  ring

/-- Given `Flow q b x v` and $s\le t$, suppose $r\ge 0$ and the initial tilted
energy is at most $r^2/2$. If $0\le x\le\pi$ and $\sigma v\ge 0$ throughout $[s,t]$ for
a fixed sign $\sigma=\pm1$, the energy loss is at most $b\sigma$ times the change in
`upperAction r` along the arc. -/
public lemma Flow.loss_upper (h : Flow q b x v) (hr : 0 ≤ r) (hst : s ≤ t)
    (he : 2 * level q b x v s ≤ r ^ 2) (hx : ∀ u ∈ Icc s t, x u ∈ Icc 0 π)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (hv : ∀ u ∈ Icc s t, 0 ≤ σ * v u) :
    level q b x v s + b * σ * upperAction r (x s) ≤
      level q b x v t + b * σ * upperAction r (x t) := by
  have hd (u : ℝ) := (h.dlevel u).fun_add
    (((upper_deriv r (x u)).comp u (h.dx u)).const_mul (b * σ))
  apply nondecreasing_between hst hd
  intro u hu
  have hs := sin_nonneg_of_nonneg_of_le_pi (hx u hu).1 (hx u hu).2
  have hE : 2 * level q b x v u ≤ r ^ 2 := by linarith [h.decrease hu.1]
  unfold level at hE
  have hpot := mul_nonneg (mul_nonneg h.hb.le h.hq.le) (hx u hu).1
  have hsq : (σ * v u) ^ 2 = v u ^ 2 := by rw [mul_pow, hσ, one_mul]
  have hvel : σ * v u ≤ sin (x u) + r := by
    by_contra! hlt
    nlinarith [mul_nonneg hs hr]
  have hp := mul_nonneg (mul_nonneg h.hb.le (hv u hu)) (sub_nonneg.mpr hvel)
  linarith only [hp, congrArg (fun y => b * y) hsq]

end EarthScience.SpinOrbit
