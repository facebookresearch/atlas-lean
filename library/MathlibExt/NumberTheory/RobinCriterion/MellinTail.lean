/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Mellin integrals on the upper half-line

For measurable real functions, absolute convergence at one real exponent suffices
for complex differentiation to its right. The gap absorbs the logarithmic weight.
-/

namespace MetaMathlibExt.Robin

/-- Integral of `f x * x^(-s)` on the real interval `1 < x < ∞`, with the usual
Bochner integral convention for a nonintegrable function. -/
@[expose] public noncomputable def tailMellin (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), (f x : ℂ) * (x : ℂ) ^ (-s)

variable {f : ℝ → ℝ} {a b : ℝ} {s : ℂ}

/-- At a real exponent the complex tail integral agrees with the real one. -/
public theorem tailMellin_real (f : ℝ → ℝ) (a : ℝ) :
    tailMellin f a = ((∫ x in Set.Ioi (1 : ℝ), f x * x ^ (-a)) : ℝ) := by
  rw [tailMellin, ← integral_complex_ofReal]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (zero_le_one.trans hx.le), Complex.ofReal_neg]

private theorem kernel_le (f : ℝ → ℝ) {x : ℝ} (hx : 1 < x) (hs : a ≤ s.re) :
    ‖(f x : ℂ) * (x : ℂ) ^ (-s)‖ ≤ ‖f x * x ^ (-a)‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.neg_re, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le (neg_le_neg hs))
    (norm_nonneg _)

private theorem kernel_meas (hf : Measurable f) (s : ℂ) :
    Measurable (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-s)) :=
  (Complex.measurable_ofReal.comp hf).mul (Complex.measurable_ofReal.pow_const _)

/-- For measurable real `f`, absolute convergence on `(1,∞)` at the real exponent `a`
implies integrability with complex weight `x^(-s)` for `a ≤ s.re`. -/
public theorem integrable_tailMellin (hf : Measurable f)
    (ha : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (hs : a ≤ s.re) :
    MeasureTheory.IntegrableOn (fun x => (f x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
  ha.norm.mono' (kernel_meas hf s).aestronglyMeasurable
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun _ hx => kernel_le f hx hs)

/-- For measurable real `f` integrable against `x^(-a)` on `(1,∞)`, a strictly larger
real exponent `b` permits one extra factor of `-log x`. -/
public theorem integrable_tail_log (hf : Measurable f)
    (ha : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (hab : a < b) :
    MeasureTheory.IntegrableOn (fun x => f x * -Real.log x * x ^ (-b)) (Set.Ioi 1) := by
  refine (ha.norm.mul_const (b - a)⁻¹).mono' (by fun_prop) ?_
  refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hx' : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (Real.log_nonneg hx'.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    _ ≤ ‖f x‖ * (x ^ (b - a) / (b - a)) * x ^ (-b) := by
      gcongr
      exact Real.log_le_rpow_div hx0.le (sub_pos.mpr hab)
    _ = _ := by
      rw [show -a = b - a + -b by ring, Real.rpow_add hx0]
      ring

/-- For measurable real `f` integrable against `x^(-a)` on `(1,∞)`, the Mellin integral
has derivative given by the extra factor `-log x` throughout `a < s.re`. -/
public theorem hasDerivAt_tailMellin (hf : Measurable f)
    (ha : MeasureTheory.IntegrableOn (fun x => f x * x ^ (-a)) (Set.Ioi 1))
    (hs : a < s.re) :
    HasDerivAt (tailMellin f) (tailMellin (fun x => f x * -Real.log x) s) s := by
  obtain ⟨b, hab, hbs⟩ := exists_between hs
  have h := integrable_tail_log hf ha hab
  have hg := hf.mul Real.measurable_log.neg
  have hu : {z : ℂ | b < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => (f x : ℂ) * (x : ℂ) ^ (-z))
    (F' := fun z x => ((f x * -Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-z)) hu
    (Filter.Eventually.of_forall fun z => (kernel_meas hf z).aestronglyMeasurable)
    (integrable_tailMellin hf ha hs.le) (kernel_meas hg s).aestronglyMeasurable
    ?_ h.norm ?_).2
  · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx z hz =>
      kernel_le (fun y => f y * -Real.log y) hx (le_of_lt hz)
  · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx z _ => ?_
    have hx0 : 0 < x := one_pos.trans hx
    have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    convert (((hasDerivAt_id' z).neg.const_cpow (Or.inl hne)).const_mul (f x : ℂ)) using 1
    simp [Complex.ofReal_log hx0.le]
    ring

end MetaMathlibExt.Robin
