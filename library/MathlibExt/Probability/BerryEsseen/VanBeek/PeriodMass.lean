/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.TrigRoots
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mass of the periodic majorant error

All nonconstant frequencies integrate to zero over a period. On the
left-open, right-closed unit interval the sawtooth is exactly the
affine function with mean zero. Thus the error over one period has
integral equal to the constant Fourier coefficient.
-/

@[expose] public noncomputable section

namespace BerryEsseen.VanBeek

open MeasureTheory Set Filter
open scoped Real

/-- The phase has norm one by `Circle.norm_coe`. -/
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  exact Circle.norm_coe _

/-- The phase is continuous by `Real.continuous_fourierChar`. -/
theorem continuous_phase : Continuous phase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

/-- The sawtooth is measurable by `Measurable.fract`. -/
theorem measurable_saw : Measurable saw :=
  measurable_const.sub measurable_neg.fract

/-- The absolute value of the sawtooth is at most one half everywhere,
by `Int.fract_nonneg` and `Int.fract_lt_one`. -/
theorem norm_saw_le (x : ℝ) : ‖saw x‖ ≤ 1 / 2 := by
  rw [Real.norm_eq_abs, abs_le, saw]
  constructor <;> linarith [Int.fract_nonneg (-x), Int.fract_lt_one (-x)]

/-- The upper interpolant of any order is continuous, by its derivative formula. -/
theorem continuous_upper (N : ℕ) : Continuous (upper N) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_upper N x).continuousAt

/-- For each order, the upper interpolant is bounded on the whole line
by `Function.Periodic.isBounded_of_continuous`. -/
theorem bounded_upper (N : ℕ) : ∃ C, ∀ x, ‖upper N x‖ ≤ C := by
  obtain ⟨C, h⟩ := ((upper_periodic N).isBounded_of_continuous one_ne_zero
    (continuous_upper N)).exists_norm_le
  exact ⟨C, fun x => h _ (mem_range_self x)⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → ℝ}

/-- Under any finite measure, the sawtooth of a measurable argument
is integrable by `Integrable.of_bound`. -/
theorem integrable_saw (hu : Measurable u) :
    Integrable (fun x => saw (u x)) μ :=
  Integrable.of_bound (measurable_saw.comp hu).aestronglyMeasurable _
    (Eventually.of_forall fun _ => norm_saw_le _)

/-- Under any finite measure, the upper interpolant of a measurable
argument is integrable by `Integrable.of_bound`. -/
theorem integrable_upper (N : ℕ) (hu : Measurable u) :
    Integrable (fun x => upper N (u x)) μ := by
  obtain ⟨C, h⟩ := bounded_upper N
  exact Integrable.of_bound ((continuous_upper N).measurable.comp hu).aestronglyMeasurable C
    (Eventually.of_forall fun _ => h _)

/-- Integration of the upper interpolant of a measurable argument
against a finite measure reduces to integration of its phases.
The constant term is multiplied by the mass of the measure. -/
theorem integral_upper (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) (hu : Measurable u) :
    (∫ x, upper N (u x) ∂μ) = μ.real univ * (1 / (2 * N)) +
      2 * (∑ k ∈ Finset.Ico 1 N, coeff N k * ∫ x, phase (k * u x) ∂μ).re := by
  let w (k : ℕ) (x : ℝ) := coeff N k * phase (k * u x)
  have hw : ∀ k ∈ Finset.Ico 1 N, Integrable (w k) μ := by
    intro k _
    apply Integrable.const_mul
    refine Integrable.of_bound
      (continuous_phase.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun _ => (norm_phase _).le
  have hi := integrable_finsetSum _ hw
  have hr := Complex.reCLM.integral_comp_comm hi
  change (∫ x, 1 / (2 * (N : ℝ)) + 2 * Complex.reCLM (∑ k ∈ Finset.Ico 1 N, w k x) ∂μ) = _
  rw [integral_add (integrable_const _) ((Complex.reCLM.integrable_comp hi).const_mul (2 : ℝ)),
    integral_const, smul_eq_mul, integral_const_mul]
  rw [hr, integral_finsetSum _ hw]
  simp only [w, integral_const_mul]
  rfl

private theorem phase_mean {k : ℕ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..1, phase (k * x) = 0 := by
  let a : ℂ := 2 * π * Complex.I * k
  have ha : a ≠ 0 := by simp [a, Real.pi_ne_zero, hk.ne']
  have hc : Continuous (fun x : ℝ => a * phase (k * x)) :=
    continuous_const.mul (continuous_phase.comp (continuous_const.mul continuous_id'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_phase k x) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, mul_zero, mul_one, phase_zero,
    ← mul_one (k : ℝ), phase_nat_mul, show phase 1 = 1 by simp [phase_eq], one_pow, sub_self] at h
  simpa only [mul_one] using (mul_eq_zero.mp h).resolve_left ha

private theorem saw_mean : ∫ x in (0 : ℝ)..1, saw x = 0 := by
  have he : ∀ x ∈ Ioc (0 : ℝ) 1, saw x = x - 1 / 2 := by
    intro x hx
    rw [saw, ← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    ring
  rw [intervalIntegral.integral_congr_ae
    (g := fun x => x - 1 / 2) (Eventually.of_forall fun x hx =>
      he x (by rwa [uIoc_of_le zero_le_one] at hx)),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (intervalIntegrable_const), integral_id, intervalIntegral.integral_const]
  norm_num

/-- On every interval of length one the integral of the upper
interpolant minus the sawtooth equals `1/(2N)`, by
`Function.Periodic.intervalIntegral_add_eq` and the vanishing of the
nonconstant modes. -/
theorem error_mean (N : ℕ) (b : ℝ) :
    ∫ x in b..b + 1, (upper N x - saw x) = 1 / (2 * N) := by
  have hp := ((upper_periodic N).sub saw_periodic).intervalIntegral_add_eq b 0
  rw [zero_add] at hp
  refine hp.trans ?_
  have hu : (∫ x in (0 : ℝ)..1, upper N x) = 1 / (2 * N) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h := integral_upper (volume.restrict (Ioc 0 1)) N measurable_id
    have hz (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : (∫ x in Ioc (0 : ℝ) 1, phase (k * id x)) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact phase_mean (Finset.mem_Ico.mp hk).1
    rw [Finset.sum_eq_zero (fun k hk => by rw [hz k hk, mul_zero])] at h
    simpa [Measure.real] using h
  change (∫ x in (0 : ℝ)..1, upper N x - saw x) = _
  have hi : IntervalIntegrable saw volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrable_saw measurable_id
  rw [intervalIntegral.integral_sub ((continuous_upper N).intervalIntegrable _ _) hi,
    hu, saw_mean, sub_zero]

/-- For period `H > 0` and arbitrary shift and starting point, the
integral of the rescaled error over one period is `H/(2N)`, by
`intervalIntegral.integral_comp_div_sub`. -/
theorem error_integral (N : ℕ) {H : ℝ} (hH : 0 < H) (x b : ℝ) :
    (∫ z in b..b + H, upper N ((z - x) / H) - saw ((z - x) / H)) = H / (2 * N) := by
  simp only [sub_div]
  rw [intervalIntegral.integral_comp_div_sub (fun y => upper N y - saw y) hH.ne' (x / H),
    add_div, div_self hH.ne', add_sub_right_comm, error_mean, smul_eq_mul]
  ring

end BerryEsseen.VanBeek
