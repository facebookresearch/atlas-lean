/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalIntegral

/-!
# The error after subtracting the double pole contribution

On the line of real part two, subtract `2π f'(0)` from the vertical integral of `f(w) / w²`.
This operation respects sums of numerators differentiable at zero and continuous on that line.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex MeasureTheory
open scoped Topology

/-- The difference between the truncated vertical integral on the line of real part two
and `2π` times the derivative of its numerator at zero. -/
noncomputable def verticalError (R : ℝ) (f : ℂ → ℂ) : ℂ :=
  vertical R 2 f - 2 * Real.pi * deriv f 0

variable {f g : ℂ → ℂ} {R : ℝ}

/-- Numerators agreeing near zero and on the line of real part two have equal errors
at every truncation height. -/
theorem verticalError_congr (h : f =ᶠ[𝓝 0] g) (hl : ∀ w : ℂ, w.re = 2 → f w = g w) :
    verticalError R f = verticalError R g := by
  unfold verticalError vertical
  rw [h.deriv_eq]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by rw [hl _ (by simp)]

private lemma vertical_integrable (hf : Continuous fun t : ℝ => f (2 + t * I)) :
    IntervalIntegrable (fun t : ℝ => f (2 + t * I) * (((2 : ℂ) + t * I) ^ 2)⁻¹)
      volume (-R) R := by
  have hn (t : ℝ) : ((2 : ℂ) + t * I) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h => ?_
    have := congrArg re h
    norm_num at this
  exact (hf.mul (Continuous.inv₀ (by fun_prop) hn)).intervalIntegrable ..

/-- The vertical error is additive on numerators differentiable at zero and continuous on
the line of real part two. -/
theorem verticalError_add (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0)
    (hf' : Continuous fun t : ℝ => f (2 + t * I))
    (hg' : Continuous fun t : ℝ => g (2 + t * I)) :
    verticalError R (fun w => f w + g w) = verticalError R f + verticalError R g := by
  simp only [verticalError, vertical, ofReal_ofNat, add_mul,
    (hf.hasDerivAt.fun_add hg.hasDerivAt).deriv,
    intervalIntegral.integral_add (vertical_integrable hf') (vertical_integrable hg')]
  ring

/-- A constant multiplier of the numerator multiplies its vertical error by the same constant,
by `deriv_const_mul_field` and `intervalIntegral.integral_const_mul`. -/
theorem verticalError_const_mul (c : ℂ) (f : ℂ → ℂ) :
    verticalError R (fun w => c * f w) = c * verticalError R f := by
  simp only [verticalError, vertical, mul_assoc, intervalIntegral.integral_const_mul,
    deriv_const_mul_field]
  ring

/-- The error of a finite sum of numerators differentiable at zero and continuous on the
line of real part two is the sum of their errors. -/
theorem verticalError_sum {ι : Type*} {S : Finset ι} {F : ι → ℂ → ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (F i) 0)
    (hc : ∀ i ∈ S, Continuous fun t : ℝ => F i (2 + t * I)) :
    verticalError R (fun w => ∑ i ∈ S, F i w) = ∑ i ∈ S, verticalError R (F i) := by
  have hd := HasDerivAt.fun_sum (A := F) (A' := fun i => deriv (F i) 0)
    (fun i hi => (hf i hi).hasDerivAt)
  simp only [verticalError, vertical, ofReal_ofNat, hd.deriv, Finset.sum_mul,
    intervalIntegral.integral_finsetSum (fun i hi => vertical_integrable (hc i hi)),
    Finset.mul_sum, Finset.sum_sub_distrib]

/-- If a numerator has norm at most `M ≥ 0` on the vertical segment of real part `a` and
height `R ≥ 0`, with `|a| ≥ 1`, its vertical integral has norm at most `π M`.
This applies `norm_vertical_le` with the unit-scale kernel alone. -/
theorem norm_vertical_le_const {a M : ℝ} (hR : 0 ≤ R) (ha : 1 ≤ |a|) (hM : 0 ≤ M)
    (hf : ∀ y ∈ Set.Icc (-R) R, ‖f (a + y * I)‖ ≤ M) :
    ‖vertical R a f‖ ≤ Real.pi * M := by
  rw [← add_zero M]
  refine norm_vertical_le hR one_pos hM le_rfl fun y hy => ?_
  rw [zero_mul, add_zero, mul_one_div, ← normSq_eq_norm_sq, normSq_apply]
  apply div_le_div₀ hM (hf _ hy) (by positivity)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im, mul_im]
  nlinarith [sq_le_sq.mpr (show |(1 : ℝ)| ≤ |a| by simpa using ha)]

end MathlibExt.NumberTheory.ShiftedZetaMoments
