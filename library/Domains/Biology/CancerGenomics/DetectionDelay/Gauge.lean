/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.LogPath
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the log-coordinate drift

Multiplication by the exponential of a spatial primitive converts the drift term into
a potential. The time derivative of that primitive occurs only in the potential.
All spatial derivatives are taken at fixed time.
-/

open Real Set Filter Topology

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

/-- Spatial primitive of the log drift divided by `σ²`. -/
def gauge (f : ℝ → ℝ) (η σ t y : ℝ) :=
  (-f t * exp (-y) - (η + σ ^ 2 / 2) * y) / σ ^ 2

/-- Candidate time derivative of `gauge`. -/
def gaugeT (f : ℝ → ℝ) (σ t y : ℝ) := -deriv f t * exp (-y) / σ ^ 2

/-- First spatial derivative of `gauge`. -/
def gaugeX (f : ℝ → ℝ) (η σ t y : ℝ) := logDrift f η σ t y / σ ^ 2

/-- Second spatial derivative of `gauge`. -/
def gaugeXX (f : ℝ → ℝ) (σ t y : ℝ) := -f t * exp (-y) / σ ^ 2

/-- Coefficient of the zeroth-order term after removing the drift. -/
def potential (f : ℝ → ℝ) (η σ t y : ℝ) :=
  -gaugeT f σ t y - σ ^ 2 / 2 * gaugeXX f σ t y - σ ^ 2 / 2 * gaugeX f η σ t y ^ 2

/-- Source of the equation after the gauge transformation. -/
def weight (f : ℝ → ℝ) (η σ t y : ℝ) := exp (gauge f η σ t y)

variable {f : ℝ → ℝ} {η σ t y : ℝ} {w wt wx wxx : ℝ → ℝ → ℝ}

/-- The three separate derivatives of the gauge for a continuously differentiable
input. -/
theorem gauge_derivatives (hf : ContDiff ℝ 1 f) (η σ t y : ℝ) :
    HasDerivAt (fun s => gauge f η σ s y) (gaugeT f σ t y) t ∧
    HasDerivAt (gauge f η σ t) (gaugeX f η σ t y) y ∧
    HasDerivAt (gaugeX f η σ t) (gaugeXX f σ t y) y := by
  have h := (hasDerivAt_id' y).neg.exp
  refine ⟨?_, ?_, ?_⟩
  · exact ((((hf.differentiable one_ne_zero t).hasDerivAt.neg.mul_const (exp (-y))).sub_const
      ((η + σ ^ 2 / 2) * y)).div_const (σ ^ 2))
  · convert ((h.const_mul (-f t)).sub ((hasDerivAt_id' y).const_mul (η + σ ^ 2 / 2))).div_const
      (σ ^ 2) using 1
    · rfl
    · simp only [gaugeX, logDrift, Pi.neg_apply]
      ring
  · convert (((h.const_mul (f t)).sub_const η).sub_const (σ ^ 2 / 2)).div_const (σ ^ 2) using 1
    · rfl
    · simp only [gaugeXX, Pi.neg_apply]
      ring

/-- For `C¹` input, the gauge, its time derivative, its two spatial derivatives,
the potential, and the weight are continuous on the whole time-space plane. -/
theorem gauge_continuity (hf : ContDiff ℝ 1 f) (η σ : ℝ) :
    Continuous (Function.uncurry (gauge f η σ)) ∧
    Continuous (Function.uncurry (gaugeT f σ)) ∧
    Continuous (Function.uncurry (gaugeX f η σ)) ∧
    Continuous (Function.uncurry (gaugeXX f σ)) ∧
    Continuous (Function.uncurry (potential f η σ)) ∧
    Continuous (Function.uncurry (weight f η σ)) := by
  have hc := hf.continuous
  have hd := hf.continuous_deriv_one
  simp only [Function.uncurry_def, potential, weight, gauge, gaugeT, gaugeX, gaugeXX, logDrift]
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- Divide a field by the exponential weight. -/
def ungauge (f : ℝ → ℝ) (η σ : ℝ) (w : ℝ → ℝ → ℝ) (t y : ℝ) := exp (-gauge f η σ t y) * w t y

/-- Candidate time derivative of the field after division by the weight. -/
def ungaugeT (f : ℝ → ℝ) (η σ : ℝ) (w wt : ℝ → ℝ → ℝ) (t y : ℝ) :=
  exp (-gauge f η σ t y) * (wt t y - gaugeT f σ t y * w t y)

/-- Candidate first spatial derivative after division by the weight. -/
def ungaugeX (f : ℝ → ℝ) (η σ : ℝ) (w wx : ℝ → ℝ → ℝ) (t y : ℝ) :=
  exp (-gauge f η σ t y) * (wx t y - gaugeX f η σ t y * w t y)

/-- Candidate second spatial derivative after division by the weight. -/
def ungaugeXX (f : ℝ → ℝ) (η σ : ℝ) (w wx wxx : ℝ → ℝ → ℝ) (t y : ℝ) :=
  exp (-gauge f η σ t y) * (wxx t y - 2 * gaugeX f η σ t y * wx t y +
    (gaugeX f η σ t y ^ 2 - gaugeXX f σ t y) * w t y)

/-- For `C¹` input, division by the weight transforms the given time derivative
relative to any set and the two ordinary spatial derivatives by the formulas below. -/
theorem ungauge_derivatives (hf : ContDiff ℝ 1 f) (η σ : ℝ) {I : Set ℝ}
    (ht : HasDerivWithinAt (fun s => w s y) (wt t y) I t)
    (hx : HasDerivAt (w t) (wx t y) y) (hxx : HasDerivAt (wx t) (wxx t y) y) :
    HasDerivWithinAt (fun s => ungauge f η σ w s y) (ungaugeT f η σ w wt t y) I t ∧
    HasDerivAt (ungauge f η σ w t) (ungaugeX f η σ w wx t y) y ∧
    HasDerivAt (ungaugeX f η σ w wx t) (ungaugeXX f η σ w wx wxx t y) y := by
  obtain ⟨dt, dx, dxx⟩ := gauge_derivatives hf η σ t y
  refine ⟨?_, ?_, ?_⟩
  · convert (dt.neg.exp.hasDerivWithinAt.mul ht) using 1
    · rfl
    · simp only [ungaugeT, Pi.neg_apply]; ring
  · convert dx.neg.exp.mul hx using 1
    · rfl
    · simp only [ungaugeX, Pi.neg_apply]; ring
  · convert dx.neg.exp.mul (hxx.sub (dxx.mul hx)) using 1
    · rfl
    · simp only [ungaugeXX, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]; ring

/-- For `C¹` input the four fields after division by the weight are jointly
continuous on any set where the input fields are jointly continuous. -/
theorem ungauge_continuity (hf : ContDiff ℝ 1 f) (η σ : ℝ) {R : Set (ℝ × ℝ)}
    (h : ContinuousOn (Function.uncurry w) R) (ht : ContinuousOn (Function.uncurry wt) R)
    (hx : ContinuousOn (Function.uncurry wx) R) (hxx : ContinuousOn (Function.uncurry wxx) R) :
    ContinuousOn (Function.uncurry (ungauge f η σ w)) R ∧
    ContinuousOn (Function.uncurry (ungaugeT f η σ w wt)) R ∧
    ContinuousOn (Function.uncurry (ungaugeX f η σ w wx)) R ∧
    ContinuousOn (Function.uncurry (ungaugeXX f η σ w wx wxx)) R := by
  obtain ⟨hA, hT, hX, hXX, _, _⟩ := gauge_continuity hf η σ
  have he := hA.neg.rexp.continuousOn (s := R)
  have h₁ := hX.continuousOn (s := R)
  exact ⟨he.mul h, he.mul (ht.sub (hT.continuousOn.mul h)), he.mul (hx.sub (h₁.mul h)),
    he.mul ((hxx.sub ((h₁.const_mul 2).mul hx)).add (((h₁.pow 2).sub hXX.continuousOn).mul h))⟩

/-- For `σ > 0`, the log-coordinate generator after division by the weight is the heat
operator plus `potential`, multiplied by the reciprocal weight. This is an algebraic
identity on arbitrary input values of `w` and its three derivative fields. -/
theorem ungauge_generator (f : ℝ → ℝ) (η : ℝ) (hσ : 0 < σ)
    (w wt wx wxx : ℝ → ℝ → ℝ) (t y : ℝ) :
    ungaugeT f η σ w wt t y + ungaugeX f η σ w wx t y * logDrift f η σ t y +
      σ ^ 2 / 2 * ungaugeXX f η σ w wx wxx t y =
      exp (-gauge f η σ t y) * (wt t y + σ ^ 2 / 2 * wxx t y + potential f η σ t y * w t y) := by
  have he : σ ^ 2 * gaugeX f η σ t y = logDrift f η σ t y := by
    unfold gaugeX
    field_simp
  rw [← he]
  unfold ungaugeT ungaugeX ungaugeXX potential
  ring

/-- For `σ > 0` and the backward equation with the exact potential and negative weight
as source, the generator after division by the weight is `-1`. -/
theorem ungauge_exact (hσ : 0 < σ)
    (h : wt t y + σ ^ 2 / 2 * wxx t y + potential f η σ t y * w t y = -weight f η σ t y)
    (wx : ℝ → ℝ → ℝ) :
    ungaugeT f η σ w wt t y + ungaugeX f η σ w wx t y * logDrift f η σ t y +
      σ ^ 2 / 2 * ungaugeXX f η σ w wx wxx t y = -1 := by
  rw [ungauge_generator f η hσ, h, weight, mul_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- For `σ > 0` and an equation with approximate potential `V` and source `-weight * χ`,
the log-coordinate generator is `-χ + (potential - V) * ungauge`. -/
theorem ungauge_perturbed (hσ : 0 < σ) {V χ : ℝ}
    (h : wt t y + σ ^ 2 / 2 * wxx t y + V * w t y = -weight f η σ t y * χ)
    (wx : ℝ → ℝ → ℝ) :
    ungaugeT f η σ w wt t y + ungaugeX f η σ w wx t y * logDrift f η σ t y +
      σ ^ 2 / 2 * ungaugeXX f η σ w wx wxx t y =
        -χ + (potential f η σ t y - V) * ungauge f η σ w t y := by
  rw [ungauge_generator f η hσ, ungauge]
  have he : exp (-gauge f η σ t y) * weight f η σ t y = 1 := by
    rw [weight, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = exp (-gauge f η σ t y) * (wt t y + σ ^ 2 / 2 * wxx t y + V * w t y) +
        (potential f η σ t y - V) * (exp (-gauge f η σ t y) * w t y) := by ring
    _ = _ := by rw [h, neg_mul, mul_neg, ← mul_assoc, he, one_mul]

end

end Domains.Biology.CancerGenomics.DetectionDelay
