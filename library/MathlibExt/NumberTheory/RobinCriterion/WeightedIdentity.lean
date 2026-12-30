/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.ErrorTransform
public import MathlibExt.NumberTheory.RobinCriterion.TaylorTail

/-!
# The complex transform of the weighted Chebyshev error

Integration by parts gives the identity for real `s > 1`. The identity theorem extends it to
the open half-plane of absolute convergence `Re s > 1`. Two derivatives cancel the
denominators in the logarithmic weight.
-/

namespace MetaMathlibExt.Robin

/-- The transform of the truncated prime-power error multiplied by `s-1`,
with the endpoint term at two subtracted. -/
@[expose] public noncomputable def errorTransform (s : ℂ) : ℂ :=
  (s - 1) * tailMellin cutError s - primeError 2 * (2 : ℂ) ^ (1 - s)

/-- If a measurable real function is absolutely integrable against `x^(-y)` on
`(1,∞)` for every real `y > c`, its transform is analytic for `Re s > c`. -/
public theorem analytic_tail {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ}
    (hi : ∀ y, c < y → MeasureTheory.IntegrableOn (fun x => f x * x ^ (-y)) (Set.Ioi 1)) :
    AnalyticOnNhd ℂ (tailMellin f) {s | c < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  obtain ⟨a, ha, ha'⟩ := exists_between (show c < s.re from hs)
  exact (hasDerivAt_tailMellin hf (hi a ha) ha').differentiableAt.differentiableWithinAt

/-- The endpoint term in `errorTransform` is entire. -/
public theorem differentiable_endpoint :
    Differentiable ℂ (fun s : ℂ => (primeError 2 : ℂ) * (2 : ℂ) ^ (1 - s)) := by
  fun_prop (disch := norm_num)

/-- Wherever the transform of the truncated error is analytic, so is `errorTransform`. -/
public theorem analytic_errorTransform {s : ℂ} (h : AnalyticAt ℂ (tailMellin cutError) s) :
    AnalyticAt ℂ errorTransform s :=
  ((analyticAt_id.sub analyticAt_const).mul h).sub (differentiable_endpoint.analyticAt s)

/-- For `Re s > 1`, the transform of the weighted relative Chebyshev error
equals the expression obtained by integration by parts. -/
public theorem weightedPsi_complex {s : ℂ} (hs : 1 < s.re) :
    errorTransform s = tailMellin (fun x => cutPsi x * logWeight x) s := by
  have h₁ : AnalyticOnNhd ℂ errorTransform {s | 1 < s.re} := fun z hz =>
    analytic_errorTransform (analytic_tail measurable_cutError (fun _ => integrable_cutError) z hz)
  have h₂ := analytic_tail measurable_weightedPsi (fun _ => integrable_weightedPsi)
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ (convex_halfSpace_re_gt 1).isPreconnected
    (show 1 < (↑(2 : ℝ) : ℂ).re by norm_num) ?_ hs
  have ht : Filter.Tendsto Complex.ofReal (nhdsWithin 2 (Set.Ioi 2))
      (nhdsWithin (↑(2 : ℝ) : ℂ) {↑(2 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using
      fun h => (show 2 < x from hx).ne' (Complex.ofReal_injective h)
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [errorTransform, tailMellin_real, tailMellin_real,
    weightedPsi_real (lt_trans (by norm_num) hx)]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow (by norm_num)]
  push_cast
  rfl

/-- For `Re s > 1` the second derivative of `errorTransform` is the transform of
the truncated relative Chebyshev error minus that transform's first derivative. -/
public theorem errorTransform_second {s : ℂ} (hs : 1 < s.re) :
    deriv (deriv errorTransform) s = tailMellin cutPsi s - deriv (tailMellin cutPsi) s := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  have he : errorTransform =ᶠ[nhds s] tailMellin (fun x => cutPsi x * logWeight x) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)]
      with z hz using weightedPsi_complex hz
  have h := he.iteratedDeriv_eq 2
  rw [tailMellin_iteratedDeriv measurable_weightedPsi (integrable_weightedPsi ha) 2 ha'] at h
  rw [show deriv (deriv errorTransform) s = iteratedDeriv 2 errorTransform s by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero], h,
    (hasDerivAt_tailMellin measurable_cutPsi (integrable_cutPsi ha) ha').deriv]
  have hi := integrable_tailMellin measurable_cutPsi (integrable_cutPsi ha) ha'.le
  have hj := integrable_tailMellin (measurable_cutPsi.mul Real.measurable_log.neg)
    (integrable_tail_log measurable_cutPsi (integrable_cutPsi ha) ha') (le_refl s.re)
  simp only [Pi.mul_apply, Pi.neg_apply] at hj
  rw [tailMellin, tailMellin, tailMellin, ← MeasureTheory.integral_sub hi hj]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hl := Real.log_pos hx
  dsimp only
  rw [← sub_mul, ← Complex.ofReal_sub]
  congr 2
  unfold logWeight
  field_simp
  ring

end MetaMathlibExt.Robin
