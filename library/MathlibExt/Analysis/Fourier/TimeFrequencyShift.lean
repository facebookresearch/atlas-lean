/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Holder

/-! # Time-frequency modulation and shifts

The operator order is `Mω ∘ Tx`, with a positive exponential sign. On complex `L²`, Mathlib's
inner product is conjugate-linear in the first argument and linear in the second. A convention
linear in the first argument instead conjugates this inner product; the unitary operators and
their adjoints are unchanged.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal InnerProductSpace

namespace TimeFrequency

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "𝓥" => (volume : Measure E)

/-- The unit phase used by modulation at frequency `ω`. -/
def phase (ω t : E) : ℂ := Real.fourierChar (inner ℝ ω t)

/-- In ordinary complex notation the phase is the positive Fourier exponential. -/
theorem phase_eq_exp (ω t : E) :
    phase ω t = Complex.exp ((↑(2 * Real.pi * inner ℝ ω t) : ℂ) * Complex.I) :=
  Real.fourierChar_apply _

@[simp] theorem norm_phase (ω t : E) : ‖phase ω t‖ = 1 := Circle.norm_coe _

@[simp] theorem phase_zero (t : E) : phase 0 t = 1 := by
  simp [phase]

private theorem phase_neg_mul (ω t : E) : phase (-ω) t * phase ω t = 1 := by
  change ((Real.fourierChar (inner ℝ (-ω) t) * Real.fourierChar (inner ℝ ω t) : Circle) : ℂ) = 1
  rw [inner_neg_left, AddChar.map_neg_eq_inv, inv_mul_cancel]
  rfl

private theorem phase_hasTemperateGrowth (ω : E) : (phase ω).HasTemperateGrowth := by
  let L : E →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ ω
  have hphase : phase ω = (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘ L := by
    funext t
    rw [phase_eq_exp]
    rfl
  rw [hphase]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp L.hasTemperateGrowth

/-- **Modulation on functions.** Multiply a signal by the positive unit phase of frequency `ω`.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
@[expose] def modulation (ω : E) (f : E → ℂ) (t : E) : ℂ := phase ω t * f t

/-- **Time-frequency shift on functions.** Translate the argument by `-x`, then modulate at
frequency `ω`, so the phase is evaluated at `t` and the signal at `t - x`.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
@[expose] def shift (x ω : E) (f : E → ℂ) (t : E) : ℂ := modulation ω (fun s ↦ f (s - x)) t

@[simp] theorem modulation_apply (ω : E) (f : E → ℂ) (t : E) :
    modulation ω f t = phase ω t * f t := rfl

@[simp] theorem shift_apply (x ω : E) (f : E → ℂ) (t : E) :
    shift x ω f t = phase ω t * f (t - x) := rfl

private theorem measurePreserving_translate (x : E) :
    MeasurePreserving (fun t ↦ t - x) 𝓥 𝓥 := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right 𝓥 (-x)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def translateIsometry (x : E) : Lp ℂ p 𝓥 →ₗᵢ[ℂ] Lp ℂ p 𝓥 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t ↦ t - x) (measurePreserving_translate x)

private theorem coe_translateIsometry (x : E) (f : Lp ℂ p 𝓥) :
    ⇑(translateIsometry x f) =ᵐ[𝓥] fun t ↦ f (t - x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translate x)

private theorem translateIsometry_neg_cancel (x : E) (f : Lp ℂ p 𝓥) :
    translateIsometry (-x) (translateIsometry x f) = f := by
  apply Lp.ext
  filter_upwards [coe_translateIsometry (-x) (translateIsometry x f),
    (measurePreserving_translate (-x)).quasiMeasurePreserving.ae_eq_comp
      (coe_translateIsometry x f)] with t ht hu
  rw [ht]
  simpa only [Function.comp_apply, sub_neg_eq_add, add_sub_cancel_right] using hu

private def translateLp (x : E) : Lp ℂ p 𝓥 ≃ₗᵢ[ℂ] Lp ℂ p 𝓥 where
  toLinearEquiv :=
    { (translateIsometry x).toLinearMap with
      invFun := translateIsometry (-x)
      left_inv := translateIsometry_neg_cancel x
      right_inv := fun f ↦ by
        change translateIsometry x (translateIsometry (-x) f) = f
        simpa only [neg_neg] using translateIsometry_neg_cancel (-x) f }
  norm_map' := (translateIsometry x).norm_map

private theorem phase_memLp (ω : E) : MemLp (phase ω) ∞ 𝓥 :=
  memLp_top_of_bound ((phase_hasTemperateGrowth ω).1.continuous.aestronglyMeasurable) 1
    (ae_of_all _ fun t ↦ (norm_phase ω t).le)

private def modulationLpCLM (ω : E) : Lp ℂ p 𝓥 →L[ℂ] Lp ℂ p 𝓥 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL 𝓥 ∞ p p ((phase_memLp ω).toLp (phase ω))

private theorem coe_modulationLpCLM (ω : E) (f : Lp ℂ p 𝓥) :
    ⇑(modulationLpCLM ω f) =ᵐ[𝓥] modulation ω f := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p)
    ((phase_memLp ω).toLp (phase ω)) f, (phase_memLp ω).coeFn_toLp] with t ht hu
  exact ht.trans (congrArg (· * f t) hu)

private theorem modulationLpCLM_neg_cancel (ω : E) (f : Lp ℂ p 𝓥) :
    modulationLpCLM (-ω) (modulationLpCLM ω f) = f := by
  apply Lp.ext
  filter_upwards [coe_modulationLpCLM (-ω) (modulationLpCLM ω f),
    coe_modulationLpCLM ω f] with t ht hu
  rw [ht, modulation, hu, modulation, ← mul_assoc, phase_neg_mul, one_mul]

/-- **Modulation on `Lᵖ`.** The modulation at frequency `ω` is a surjective complex-linear
isometry, with inverse given by the opposite frequency. In particular it is unitary on `L²`.

The reference gives the operator formula; the properties above are proved here using Mathlib.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
def modulationLp (ω : E) : Lp ℂ p 𝓥 ≃ₗᵢ[ℂ] Lp ℂ p 𝓥 where
  toLinearEquiv :=
    { (modulationLpCLM ω).toLinearMap with
      invFun := modulationLpCLM (-ω)
      left_inv := modulationLpCLM_neg_cancel ω
      right_inv := fun f ↦ by
        change modulationLpCLM ω (modulationLpCLM (-ω) f) = f
        simpa only [neg_neg] using modulationLpCLM_neg_cancel (-ω) f }
  norm_map' f := by
    change ‖modulationLpCLM ω f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (modulationLpCLM ω f))
      (Lp.aestronglyMeasurable f)
    filter_upwards [coe_modulationLpCLM ω f] with t h
    rw [h, modulation, norm_mul, norm_phase, one_mul]

/-- Almost everywhere, `Lᵖ` modulation acts by the pointwise modulation formula. -/
theorem coe_modulationLp (ω : E) (f : Lp ℂ p 𝓥) :
    ⇑(modulationLp ω f) =ᵐ[𝓥] modulation ω f := coe_modulationLpCLM ω f

/-- **Time-frequency shift on `Lᵖ`.** Translation followed by modulation is a surjective
complex-linear isometry for `1 ≤ p`, including `p = ∞`. It is unitary on `L²`.

The reference gives the operator formula; the properties above are proved here using Mathlib.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
def shiftLp (x ω : E) : Lp ℂ p 𝓥 ≃ₗᵢ[ℂ] Lp ℂ p 𝓥 :=
  (translateLp x).trans (modulationLp ω)

/-- Almost everywhere, the composite shift on `Lᵖ` has the pointwise formula. -/
theorem coe_shiftLp (x ω : E) (f : Lp ℂ p 𝓥) :
    ⇑(shiftLp x ω f) =ᵐ[𝓥] shift x ω f := by
  change ⇑(modulationLp ω (translateLp x f)) =ᵐ[𝓥] shift x ω f
  filter_upwards [coe_modulationLp ω (translateLp x f), coe_translateIsometry x f] with t ht hu
  rw [ht, modulation]
  exact congrArg (phase ω t * ·) hu

/-- The adjoint of `L²` modulation is modulation at the opposite frequency. -/
theorem modulationL2_adjoint (ω : E) :
    ContinuousLinearMap.adjoint (modulationLp (p := 2) ω : Lp ℂ 2 𝓥 →L[ℂ] Lp ℂ 2 𝓥) =
      (modulationLp (p := 2) (-ω) : Lp ℂ 2 𝓥 →L[ℂ] Lp ℂ 2 𝓥) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro f
  rfl

/-- The adjoint of an `L²` time-frequency shift first modulates at `-ω` and then translates
by `-x`. This is the adjoint for Mathlib's conjugate-linear-first inner product; it is the same
operator when the inner product convention is linear in the first argument. -/
theorem coe_shiftL2_adjoint (x ω : E) (f : Lp ℂ 2 𝓥) :
    ⇑(ContinuousLinearMap.adjoint (shiftLp (p := 2) x ω : Lp ℂ 2 𝓥 →L[ℂ] Lp ℂ 2 𝓥) f) =ᵐ[𝓥]
      fun t ↦ modulation (-ω) f (t + x) := by
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  change ⇑(translateIsometry (-x) (modulationLpCLM (-ω) f)) =ᵐ[𝓥] _
  filter_upwards [coe_translateIsometry (-x) (modulationLpCLM (-ω) f),
    (measurePreserving_translate (-x)).quasiMeasurePreserving.ae_eq_comp
      (coe_modulationLpCLM (-ω) f)] with t ht hu
  rw [ht]
  simpa only [Function.comp_apply, sub_neg_eq_add] using hu

local notation "S" => SchwartzMap E ℂ

private def modulationSchwartzCLM (ω : E) : S →L[ℂ] S :=
  SchwartzMap.smulLeftCLM ℂ (phase ω)

private theorem modulationSchwartzCLM_apply (ω : E) (f : S) (t : E) :
    modulationSchwartzCLM ω f t = modulation ω f t := by
  simpa only [modulationSchwartzCLM, modulation, smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (phase_hasTemperateGrowth ω) f t

private theorem modulationSchwartzCLM_neg_cancel (ω : E) (f : S) :
    modulationSchwartzCLM (-ω) (modulationSchwartzCLM ω f) = f := by
  ext t
  rw [modulationSchwartzCLM_apply, modulation, modulationSchwartzCLM_apply, modulation,
    ← mul_assoc, phase_neg_mul, one_mul]

/-- **Schwartz modulation.** Multiplication by the Fourier phase is a continuous complex-linear
Schwartz automorphism, inverted by modulation at the opposite frequency.

The reference gives the operator formula; the properties above are proved here using Mathlib.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
def modulationSchwartz (ω : E) : S ≃L[ℂ] S where
  toLinearEquiv :=
    { (modulationSchwartzCLM ω).toLinearMap with
      invFun := modulationSchwartzCLM (-ω)
      left_inv := modulationSchwartzCLM_neg_cancel ω
      right_inv := fun f ↦ by
        change modulationSchwartzCLM ω (modulationSchwartzCLM (-ω) f) = f
        simpa only [neg_neg] using modulationSchwartzCLM_neg_cancel (-ω) f }
  continuous_toFun := (modulationSchwartzCLM ω).continuous
  continuous_invFun := (modulationSchwartzCLM (-ω)).continuous

/-- The Schwartz modulation has the pointwise formula. -/
theorem modulationSchwartz_apply (ω : E) (f : S) (t : E) :
    modulationSchwartz ω f t = modulation ω f t := modulationSchwartzCLM_apply ω f t

private def translateSchwartz (x : E) : S ≃L[ℂ] S where
  toLinearEquiv :=
    { (SchwartzMap.compSubConstCLM ℂ x).toLinearMap with
      invFun := SchwartzMap.compSubConstCLM ℂ (-x)
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp }
  continuous_toFun := (SchwartzMap.compSubConstCLM ℂ x).continuous
  continuous_invFun := (SchwartzMap.compSubConstCLM ℂ (-x)).continuous

/-- **Schwartz time-frequency shift.** Mathlib's Schwartz translation followed by modulation is
a continuous complex-linear automorphism.

The reference gives the operator formula; the properties above are proved here using Mathlib.

Source: [K. Gröchenig, *Linear Independence of Time-Frequency Shifts?*
(§1, displayed time-frequency shift, p. 1)][grochenig2014shifts]. -/
def shiftSchwartz (x ω : E) : S ≃L[ℂ] S := (translateSchwartz x).trans (modulationSchwartz ω)

/-- The Schwartz shift is translation of the signal argument followed by the unit phase. -/
theorem shiftSchwartz_apply (x ω : E) (f : S) (t : E) :
    shiftSchwartz x ω f t = shift x ω f t := by
  change modulationSchwartz ω (SchwartzMap.compSubConstCLM ℂ x f) t = shift x ω f t
  rw [modulationSchwartz_apply, modulation, SchwartzMap.compSubConstCLM_apply]
  rfl

end

end TimeFrequency
