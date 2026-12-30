/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LogNormJensen
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Averages over rotations of the plane

Replacing an integrable function on `ℂ` by its circle averages about the origin does not change its
integral. This is used to average Jensen's formula with a movable centre against radial kernels. The
file also records that `log ‖g‖` is locally integrable for a meromorphic function `g`.
-/

public section

open MeasureTheory Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

-- The map `(α, t) ↦ (α, exp (i α) t)` preserves the product measure.
theorem measurePreserving_rotation (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (fun q : ℝ × ℂ ↦ (q.1, Complex.exp (q.1 * Complex.I) * q.2))
      (μ.prod volume) (μ.prod volume) := by
  refine (MeasurePreserving.id μ).skew_product
    (g := fun α t ↦ Complex.exp ((α : ℂ) * Complex.I) * t) (by fun_prop) (ae_of_all _ fun α ↦ ?_)
  have h1 := (rotation (Circle.exp α)).measurePreserving
  have h2 : (fun t : ℂ ↦ Complex.exp ((α : ℂ) * Complex.I) * t) = rotation (Circle.exp α) := by
    ext t
    simp [rotation_apply, Circle.coe_exp]
  rw [h2]
  exact h1.map_eq

theorem circleAverage_zero_norm_eq (Φ : ℂ → ℝ) (t : ℂ) :
    circleAverage Φ 0 ‖t‖ =
      (2 * π)⁻¹ * ∫ α in 0..2 * π, Φ (Complex.exp ((α : ℂ) * Complex.I) * t) := by
  rw [circleAverage_eq_integral_add t.arg, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  simp only [circleMap, zero_add]
  congr 1
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I t]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Replacing an integrable function by its circle averages about the origin preserves its
integral. -/
theorem integrable_circleAverage_norm {Φ : ℂ → ℝ} (hΦ : Integrable Φ) :
    Integrable (fun t : ℂ ↦ circleAverage Φ 0 ‖t‖) ∧
      ∫ t : ℂ, circleAverage Φ 0 ‖t‖ = ∫ t, Φ t := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict_Ioc 0 (2 * π)
  have h1 : Integrable (fun q : ℝ × ℂ ↦ Φ q.2) (μ.prod volume) := hΦ.comp_snd μ
  have h2 : Integrable (fun q : ℝ × ℂ ↦ Φ (Complex.exp ((q.1 : ℂ) * Complex.I) * q.2))
      (μ.prod volume) := (measurePreserving_rotation μ).integrable_comp_of_integrable h1
  have h3 (t : ℂ) : circleAverage Φ 0 ‖t‖ =
      (2 * π)⁻¹ * ∫ α, Φ (Complex.exp ((α : ℂ) * Complex.I) * t) ∂μ := by
    rw [circleAverage_zero_norm_eq, intervalIntegral.integral_of_le h2π.le]
  have h4 : ∀ α : ℝ, ∫ t, Φ (Complex.exp ((α : ℂ) * Complex.I) * t) = ∫ t, Φ t := by
    intro α
    have h5 := (rotation (Circle.exp α)).measurePreserving
    have h6 := h5.integral_comp' (f := (rotation (Circle.exp α)).toMeasurableEquiv) Φ
    simpa [rotation_apply, Circle.coe_exp] using h6
  simp only [h3]
  refine ⟨h2.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap (f := fun (t : ℂ) (α : ℝ) ↦
    Φ (Complex.exp ((α : ℂ) * Complex.I) * t)) h2.swap]
  simp only [h4, integral_const, smul_eq_mul]
  have h5 : μ.real univ = 2 * π := by
    simp [μ, measureReal_def, pi_pos.le]
  rw [h5]
  field_simp

theorem abs_log_norm_le (w : ℂ) : |Real.log ‖w‖| ≤ ‖w‖⁻¹ + ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h2 := Real.log_le_sub_one_of_pos h1
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
    rw [Real.log_inv] at h3
    have h4 := inv_pos.2 h1
    rw [abs_le]
    constructor <;> linarith

-- `log ‖· - u‖` is integrable on discs.
theorem integrableOn_log_norm_sub (u : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ Real.log ‖z - u‖) (closedBall 0 R) := by
  obtain ⟨C, -, hC⟩ := exists_forall_setIntegral_inv_norm_sub_le R
  have h1 : IntegrableOn (fun z : ℂ ↦ ‖z - u‖) (closedBall 0 R) :=
    (by fun_prop : Continuous fun z : ℂ ↦ ‖z - u‖).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  refine Integrable.mono' ((hC u).1.add h1) (Real.measurable_log.comp
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z - u‖)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_norm_le _

-- `log ‖g‖` is integrable on discs, for a meromorphic function `g`.
theorem integrableOn_log_norm {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) (R : ℝ) :
    IntegrableOn (fun z ↦ Real.log ‖g z‖) (closedBall 0 R) := by
  have hgU : MeromorphicOn g (closedBall 0 R) := fun z _ ↦ hg z
  have hfin := (divisor g (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)
  obtain ⟨h, hh, hne, heq⟩ := hgU.extract_zeros_poles (fun u ↦ hord u) hfin
  have h1 := MeromorphicOn.extract_zeros_poles_log hne heq
  have h2 := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ))
    measurableSet_closedBall h1
  have h3 : IntegrableOn (fun z ↦ Real.log ‖h z‖) (closedBall 0 R) := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz ↦ ?_
    have h4 := ((hh z hz).harmonicAt_log_norm (hne ⟨z, hz⟩)).1.continuousAt
    exact h4.continuousWithinAt
  have h4 : IntegrableOn (∑ᶠ u, fun z : ℂ ↦
      ((divisor g (closedBall 0 R) u : ℤ) : ℝ) * Real.log ‖z - u‖) (closedBall 0 R) := by
    refine finsum_induction (p := fun F : ℂ → ℝ ↦ IntegrableOn F (closedBall 0 R)) ?_ ?_ ?_
    · exact integrableOn_zero
    · exact fun F G hF hG ↦ hF.add hG
    · exact fun u ↦ (integrableOn_log_norm_sub u R).const_mul _
  exact (h4.add h3).congr (EventuallyEq.symm h2)

theorem locallyIntegrable_log_norm {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : ∀ z, meromorphicOrderAt g z ≠ ⊤) :
    LocallyIntegrable (fun z ↦ Real.log ‖g z‖) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (integrableOn_log_norm hg hord R).mono_set hR

theorem measurable_log_norm {g : ℂ → ℂ} (hg : Meromorphic g) :
    Measurable (fun z ↦ Real.log ‖g z‖) :=
  Real.measurable_log.comp hg.measurable.norm

end ValueDistribution
