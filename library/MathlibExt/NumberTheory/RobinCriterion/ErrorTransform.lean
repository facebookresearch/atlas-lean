/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.ConverseTail

/-!
# Integration by parts for the truncated prime-power error

For real `s > 1` the boundary term at two survives when the upper endpoint tends to infinity.
The new integrand is the truncated relative Chebyshev error times `logWeight x` and `x^(-s)`.
-/

namespace MetaMathlibExt.Robin

/-- The relative error `(ψ(x)-x)/x` for `x > 2`, zero elsewhere. -/
@[expose] public noncomputable def cutPsi : ℝ → ℝ :=
  (Set.Ioi 2).indicator fun x => (Chebyshev.psi x - x) / x

/-- The truncated relative error is measurable. -/
public theorem measurable_cutPsi : Measurable cutPsi :=
  ((Chebyshev.psi_mono.measurable.sub measurable_id').div measurable_id').indicator
    measurableSet_Ioi

/-- The product of the truncated relative error and the logarithmic weight is measurable. -/
public theorem measurable_weightedPsi : Measurable (fun x => cutPsi x * logWeight x) := by
  unfold logWeight
  have := measurable_cutPsi
  fun_prop

private theorem cutPsi_bound (x : ℝ) : ‖cutPsi x‖ ≤ Real.log 4 + 5 := by
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases hx : 2 < x
  · have hp : 0 < x := by linarith
    rw [cutPsi, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> nlinarith [Chebyshev.psi_nonneg x, Chebyshev.psi_le_const_mul_self hp.le]
  · rw [cutPsi, Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- The relative error above two is absolutely integrable with weight `x^(-s)`
on `(1,∞)` for real `s > 1`. -/
public theorem integrable_cutPsi {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => cutPsi x * x ^ (-s)) (Set.Ioi 1) := by
  refine (HasTailIntegral.constant hs (Real.log 4 + 5)).1.mono'
    (measurable_cutPsi.mul (measurable_id'.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := Real.rpow_nonneg (zero_le_one.trans hx.le) (-s)
  rw [norm_mul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (cutPsi_bound x) hp

/-- For real `s > 1` the extra factor `logWeight` preserves absolute convergence of
the transform of the relative error above two. -/
public theorem integrable_weightedPsi {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => cutPsi x * logWeight x * x ^ (-s)) (Set.Ioi 1) := by
  refine ((integrable_cutPsi hs).norm.mul_const (logWeight 2)).mono'
    (measurable_weightedPsi.mul (measurable_id'.pow_const _)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : 2 < x
  · have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp : 0 < Real.log x := Real.log_pos (by linarith)
    rw [mul_right_comm, norm_mul, Real.norm_of_nonneg (show 0 ≤ logWeight x by
      unfold logWeight; positivity)]
    unfold logWeight
    gcongr
  · simp [cutPsi, Set.indicator_of_notMem (show x ∉ Set.Ioi 2 from hx)]

private theorem weighted_deriv (s : ℝ) {x : ℝ} (hx : 2 < x) :
    HasDerivWithinAt (fun y => primeError y * y ^ (1 - s))
      (cutPsi x * logWeight x * x ^ (-s) - (s - 1) * (cutError x * x ^ (-s))) (Set.Ioi x) x := by
  have hp : 0 < x := by linarith
  have h := (primeError_deriv (show 1 < x by linarith)).mul
    ((hasDerivAt_id' x).rpow_const (p := 1 - s) (Or.inl hp.ne')).hasDerivWithinAt
  convert h.mono Set.Ioi_subset_Ici_self using 1
  rw [cutPsi, cutError, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
    show 1 - s - 1 = -s by ring, sub_eq_add_neg 1, Real.rpow_add hp, Real.rpow_one]
  field_simp
  ring

/-- For real `s > 1`, integration by parts identifies the weighted relative error
transform with `(s-1)` times the truncated error transform minus the boundary term at two. -/
public theorem weightedPsi_real {s : ℝ} (hs : 1 < s) :
    (∫ x in Set.Ioi (1 : ℝ), cutPsi x * logWeight x * x ^ (-s)) =
      (s - 1) * (∫ x in Set.Ioi (1 : ℝ), cutError x * x ^ (-s)) -
        primeError 2 * (2 : ℝ) ^ (1 - s) := by
  let f := fun x => cutPsi x * logWeight x * x ^ (-s) - (s - 1) * (cutError x * x ^ (-s))
  have hi := integrable_weightedPsi hs
  have hj := (integrable_cutError hs).const_mul (s - 1)
  have hf : MeasureTheory.IntegrableOn f (Set.Ioi 2) :=
    (hi.sub hj).mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have ht : Filter.Tendsto (fun x => primeError x * x ^ (1 - s)) Filter.atTop (nhds 0) := by
    simpa [neg_sub] using primeError_tendsto.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hs))
  have he : (∫ x in Set.Ioi (2 : ℝ), f x) = 0 - primeError 2 * (2 : ℝ) ^ (1 - s) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hf Filter.tendsto_id)
      (ht.sub_const _) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR
      ((continuousOn_primeError.mono (fun x hx => by
        exact lt_of_lt_of_le (by norm_num) hx.1)).mul ?_) (fun x hx => weighted_deriv s hx.1) ?_
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (by
        change x ≠ 0
        linarith [hx.1])
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hf.mono_set fun _ hx => hx.1
  have hz (x : ℝ) (hx : ¬2 < x) : f x = 0 := by
    simp [f, cutPsi, cutError, Set.indicator_of_notMem (show x ∉ Set.Ioi 2 from hx)]
  have h₁ : (∫ x in Set.Ioi (1 : ℝ), f x) = ∫ x, f x :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hz x (fun h => hx (lt_trans (by norm_num) h))
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← h₁] at he
  unfold f at he
  rw [MeasureTheory.integral_sub hi hj, MeasureTheory.integral_const_mul] at he
  linarith

end MetaMathlibExt.Robin
