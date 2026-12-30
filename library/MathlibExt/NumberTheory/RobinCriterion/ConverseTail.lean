/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PrimeErrorLimit
public import MathlibExt.NumberTheory.RobinCriterion.TailIntegral

/-!
# Truncating the prime-power error

Set the prime-power error to zero on `x ≤ 2` to avoid the singularity of the logarithmic
weights at one. Boundedness and convergence to zero give a vanishing residue limit as the real
exponent decreases to one. If Robin's strict inequality holds for all natural numbers
`n > 5040`, there exists `C > 0` with `cutError x ≤ C / √x` for every `x > 1`.
-/

namespace MetaMathlibExt.Robin

/-- The centered prime-power error above two, set to zero at and below two. -/
@[expose] public noncomputable def cutError : ℝ → ℝ := (Set.Ioi 2).indicator primeError

/-- The truncated error is measurable on the real line. -/
public theorem measurable_cutError : Measurable cutError := by
  classical
  have hc : ContinuousOn primeError (Set.Ioi 2) :=
    continuousOn_primeError.mono (Set.Ioi_subset_Ioi (by norm_num))
  exact hc.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn measurableSet_Ioi

private theorem cut_bound : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖cutError x‖ ≤ M := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp primeError_tendsto 1 one_pos)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn primeError (Set.Icc 2 R) from continuousOn_primeError.mono
      fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  refine ⟨max 1 M, lt_of_lt_of_le one_pos (le_max_left _ _), fun x => ?_⟩
  by_cases hx : 2 < x
  · rw [cutError, Set.indicator_of_mem hx]
    rcases le_total x R with hr | hr
    · exact (hM x ⟨hx.le, hr⟩).trans (le_max_right _ _)
    · simpa using (hR _ hr).le.trans (le_max_left 1 M)
  · rw [cutError, Set.indicator_of_notMem hx, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- For real `s > 1` the truncated error is absolutely integrable against `x^(-s)`
on the interval `(1,∞)`. -/
public theorem integrable_cutError {s : ℝ} (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => cutError x * x ^ (-s)) (Set.Ioi 1) := by
  obtain ⟨M, _, hM⟩ := cut_bound
  refine (HasTailIntegral.constant hs M).1.mono'
    (measurable_cutError.mul (measurable_id'.pow_const _)).aestronglyMeasurable ?_
  refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hp := Real.rpow_nonneg (zero_le_one.trans hx.le) (-s)
  rw [norm_mul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (hM _) hp

/-- If Robin's strict inequality holds for all natural numbers above 5040, there is a constant
`C > 0` such that `cutError x ≤ C / √x` for every real `x > 1`. -/
public theorem majorant_of_robin
    (h : ∀ n : ℕ, 5040 < n → (ArithmeticFunction.sigma 1 n : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x → cutError x ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨M, hM, hb⟩ := cut_bound
  refine ⟨8 + M * Real.sqrt 1000, by positivity, fun x hx => ?_⟩
  have hp := zero_lt_one.trans hx
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  rcases le_total 1000 x with hr | hr
  · rw [cutError, Set.indicator_of_mem (show 2 < x by linarith)]
    exact (primeError_of_robin h hr).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · apply (le_div_iff₀ (Real.sqrt_pos.2 hp)).2
    exact (mul_le_mul ((le_abs_self _).trans (hb _)) (Real.sqrt_le_sqrt hr)
      (Real.sqrt_nonneg _) hM.le).trans (le_add_of_nonneg_left (by norm_num))

/-- If `‖f x‖ ≤ M` everywhere with `M > 0` and `f` tends to zero at positive infinity,
its tail transform times `s-1` tends to zero as the real exponent tends to one from above. -/
public theorem residue_limit {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, ‖f x‖ ≤ M) (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * tailMellin f s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε))
  let B := max 1 R
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K := M * B ^ 2
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 1 < 1 + ε / 2 / K by linarith [show 0 < ε / 2 / K by positivity]))]
    with s hs hs'
  change 1 < s at hs
  change s < 1 + ε / 2 / K at hs'
  have hi := HasTailIntegral.constant hs (ε / 2)
  have hj := HasTailIntegral.constant (show (1 : ℝ) < 2 by norm_num) K
  have he : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)),
      ‖f x * x ^ (-s)‖ ≤ ε / 2 * x ^ (-s) + K * x ^ (-(2 : ℝ)) := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx' : 1 < x := hx
    have hx0 := one_pos.trans hx'
    have hp := Real.rpow_nonneg hx0.le (-s)
    rw [norm_mul, Real.norm_of_nonneg hp]
    rcases le_total R x with hr | hr
    · exact (mul_le_mul_of_nonneg_right (by simpa using (hR x hr).le : ‖f x‖ ≤ ε / 2)
        hp).trans (le_add_of_nonneg_right (by positivity))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [Real.rpow_neg hx0.le 2, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hx'.le (by linarith : -s ≤ 0)
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) h₁).trans (hb x))
        (pow_le_pow_left₀ hx0.le (hr.trans (le_max_right _ _)) 2) (by positivity) hM.le
  have h₁ := MeasureTheory.norm_integral_le_of_norm_le (hi.1.add hj.1) he
  simp only [Pi.add_apply] at h₁
  rw [MeasureTheory.integral_add hi.1 hj.1, hi.2, hj.2] at h₁
  rw [dist_zero_right, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs).le, tailMellin_real, Complex.norm_real]
  refine (mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hs).le).trans_lt ?_
  rw [mul_add, mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
  norm_num
  linarith [(lt_div_iff₀ hk).mp (show s - 1 < ε / 2 / K by linarith)]

/-- For the truncated error the transform times `s-1` tends to zero as the real
exponent approaches one from above. -/
public theorem cutError_limit :
    Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * tailMellin cutError s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  obtain ⟨_, hp, hb⟩ := cut_bound
  apply residue_limit hp hb
  apply primeError_tendsto.congr'
  filter_upwards [Filter.eventually_gt_atTop 2] with x hx
  exact (Set.indicator_of_mem hx primeError).symm

end MetaMathlibExt.Robin
