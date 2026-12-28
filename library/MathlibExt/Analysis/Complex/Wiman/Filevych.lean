/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Wiman.CorrectedEstimateAbsorption
public import MathlibExt.Analysis.Complex.Wiman.CorrectedMajorantBoundOffExceptionalSet
public import MathlibExt.MeasureTheory.Measure.Lebesgue.Finite
public import MathlibExt.Analysis.Complex.Wiman.MaximumModulusLeMajorant
public import MathlibExt.Analysis.Complex.Wiman.MaximumTermLeModulus
public import MathlibExt.Analysis.Complex.Wiman.MaximumTermTendsToInfinity

/-!
# An unbounded-radius Wiman corollary

This file proves a strict corollary of the classical theorem quoted in
P. Filevych, *The Baire categories and Wiman's inequality for entire functions*,
Matematychni Studii 20(2) (2003), 215–221, DOI: 10.30970/ms.20.2.215-221.

The cited theorem applies to every entire function and every exponent greater
than `1 / 2`, and states that the exceptional radii have finite logarithmic
measure. The result below instead assumes only that `f` is non-constant, fixes
the exponent to `2 / 3`, and concludes only that suitable radii are unbounded. The
transcendental case is the special case that needs the corrected Wiman estimate.
For a non-constant polynomial the inequality holds at every large radius, since
`M(r)` is at most the number of nonzero coefficients times `μ(r)`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Set

noncomputable section

/-- **The maximum term tends to infinity along logarithmic radii.** Let $f$ be a non-constant
entire function with Taylor coefficients $a_n$ at the origin and maximum term
$\mu(r) = \sup_{n \ge 0} |a_n| |r|^n$. Then $\mu(e^x) \to \infty$ as $x \to \infty$.
Transcendental entire functions are a special case. -/
theorem tendsto_wimanMaximumTerm_exp_atTop
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) :
    Tendsto (fun x : ℝ => wimanMaximumTerm f (Real.exp x)) atTop atTop := by
  obtain ⟨n, hn, hcoeff⟩ : ∃ n, n ≠ 0 ∧ wimanTaylorCoefficient f n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnc
    refine ⟨wimanTaylorCoefficient f 0, fun z => ?_⟩
    rw [← (hasSum_wimanTaylorCoefficient_mul_pow f hf z).tsum_eq,
      tsum_eq_single 0 (fun n hn => by simp [hcon n hn])]
    simp
  have hcoeffnorm : 0 < ‖wimanTaylorCoefficient f n‖ := norm_pos_iff.mpr hcoeff
  have hterm : Tendsto (fun r : ℝ ↦ wimanTerm f r n) atTop atTop := by
    have hraw :
        Tendsto (fun r : ℝ ↦ ‖wimanTaylorCoefficient f n‖ * r ^ n) atTop atTop :=
      tendsto_const_mul_pow_atTop hn hcoeffnorm
    refine hraw.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simp only [wimanTerm, abs_of_nonneg hr]
  have hmax : Tendsto (wimanMaximumTerm f) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hterm
    filter_upwards with r
    exact wimanTerm_le_wimanMaximumTerm f hf r n
  exact hmax.comp Real.tendsto_exp_atTop

/-- **Wiman's inequality with exponent $2/3$ at arbitrarily large radii.** Let $f$ be a
non-constant entire function with Taylor coefficients $a_n$ at the origin, maximum modulus
$M(r) = \sup_{|z| = |r|} |f(z)|$ and maximum term $\mu(r) = \sup_{n \ge 0} |a_n| |r|^n$. Then
for every real $R$ there is a real $r > R$ with $M(r) \le \mu(r) (\log \mu(r))^{2/3}$.

The case of a transcendental entire function is a special case. For a non-constant polynomial,
$M(r) \le N \mu(r)$, where $N$ is the number of nonzero coefficients, so the inequality holds at
every large radius.

Source: Filevych (2003), Matematychni Studii 20(2), 215–221. This is a strict corollary of,
not the full theorem stated in, that paper. -/
theorem exists_wiman_radius_two_thirds
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ c : ℂ, ∀ z, f z = c) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ wimanMaximumModulus f r ≤
        wimanMaximumTerm f r *
          Real.log (wimanMaximumTerm f r) ^ (2 / 3 : ℝ) := by
  have hμ := tendsto_wimanMaximumTerm_exp_atTop f hf hnc
  by_cases hfin : (Function.support (wimanTaylorCoefficient f)).Finite
  · -- Polynomial case: `M(r) ≤ M_f(r) ≤ N μ(r)` and `(log μ(r)) ^ (2 / 3) → ∞`.
    let s : Finset ℕ := hfin.toFinset
    have hlog : Tendsto
        (fun x : ℝ => Real.log (wimanMaximumTerm f (Real.exp x)) ^ (2 / 3 : ℝ))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        (Real.tendsto_log_atTop.comp hμ)
    obtain ⟨x, ⟨hRx, hcard⟩, hμ0⟩ :=
      (((Real.tendsto_exp_atTop.eventually (eventually_gt_atTop R)).and
        (hlog.eventually (eventually_ge_atTop (s.card : ℝ)))).and
        (hμ.eventually (eventually_ge_atTop 0))).exists
    refine ⟨Real.exp x, hRx, ?_⟩
    have hzero : ∀ n ∉ s, wimanTerm f (Real.exp x) n = 0 := by
      intro n hn
      have hcoeff : wimanTaylorCoefficient f n = 0 := by
        simpa [s, Function.mem_support] using hn
      simp [wimanTerm, hcoeff]
    calc wimanMaximumModulus f (Real.exp x) ≤ wimanMajorant f (Real.exp x) :=
          wimanMaximumModulus_le_wimanMajorant f hf (Real.exp_pos x).le
      _ = ∑ n ∈ s, wimanTerm f (Real.exp x) n := by rw [wimanMajorant, tsum_eq_sum hzero]
      _ ≤ ∑ _n ∈ s, wimanMaximumTerm f (Real.exp x) :=
          Finset.sum_le_sum fun n _ => wimanTerm_le_wimanMaximumTerm f hf (Real.exp x) n
      _ = (s.card : ℝ) * wimanMaximumTerm f (Real.exp x) := by simp
      _ ≤ Real.log (wimanMaximumTerm f (Real.exp x)) ^ (2 / 3 : ℝ) *
            wimanMaximumTerm f (Real.exp x) :=
          mul_le_mul_of_nonneg_right hcard hμ0
      _ = _ := mul_comm _ _
  -- Transcendental case: an infinite coefficient support rules out polynomials.
  have htrans : IsTranscendental f := by
    rintro ⟨p, hp⟩
    have hcoeffEq : ∀ n, wimanTaylorCoefficient f n = p.coeff n := by
      intro n
      have hfun : f = fun z => p.eval z := funext hp
      have hiter : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ => p.eval z) =
          fun z => (Polynomial.derivative^[k] p).eval z := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [iteratedDeriv_succ, ih]
          funext z
          rw [Polynomial.deriv, Function.iterate_succ_apply']
      rw [wimanTaylorCoefficient, hfun, hiter n]
      beta_reduce
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, nsmul_eq_mul]
      have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
    apply hfin
    refine p.support.finite_toSet.subset fun n hn => ?_
    have : wimanTaylorCoefficient f n ≠ 0 := hn
    rw [hcoeffEq n] at this
    simpa using this
  obtain ⟨C, x₀, hC, hfinite, hmajorant⟩ :=
    wimanMajorant_bound_off_exceptionalSet f hf htrans
  obtain ⟨U, _hU, habsorb⟩ :=
    eventually_absorb_corrected_wiman_exponent C hC
  have hrequirements :
      ∀ᶠ x : ℝ in atTop,
        x₀ ≤ x ∧ R < Real.exp x ∧
          U ≤ wimanMaximumTerm f (Real.exp x) := by
    filter_upwards [eventually_ge_atTop x₀,
      Real.tendsto_exp_atTop.eventually (eventually_gt_atTop R),
      hμ.eventually
        (eventually_ge_atTop U)] with x hx₀ hR hU
    exact ⟨hx₀, hR, hU⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 hrequirements
  obtain ⟨x, hXx, hxgood⟩ :=
    MeasureTheory.exists_gt_not_mem_of_volume_lt_top
      (wimanExceptionalSet f x₀) hfinite X
  rcases hX x hXx.le with ⟨hx₀, hR, hU⟩
  let r : ℝ := Real.exp x
  have hr : 0 < r := by
    simpa only [r] using Real.exp_pos x
  have hUterm : U ≤ wimanMaximumTerm f r := by
    simpa only [r] using hU
  have htermModulus :
      wimanMaximumTerm f r ≤ wimanMaximumModulus f r :=
    wimanMaximumTerm_le_wimanMaximumModulus f hf hr
  have hmodulusMajorant :
      wimanMaximumModulus f r ≤ wimanMajorant f r :=
    wimanMaximumModulus_le_wimanMajorant f hf hr.le
  have htermMajorant :
      wimanMaximumTerm f r ≤ wimanMajorant f r :=
    htermModulus.trans hmodulusMajorant
  have hcorrected :
      wimanMajorant f r ≤
        C * wimanMaximumTerm f r *
          (1 + Real.log (wimanMajorant f r) ^ (81 / 128 : ℝ)) := by
    simpa only [r, wimanGrowth] using hmajorant x hx₀ hxgood
  have habsorbed :
      wimanMajorant f r ≤
        wimanMaximumTerm f r *
          Real.log (wimanMaximumTerm f r) ^ (2 / 3 : ℝ) :=
    habsorb (wimanMaximumTerm f r) (wimanMajorant f r)
      hUterm htermMajorant hcorrected
  exact ⟨r, by simpa only [r] using hR, hmodulusMajorant.trans habsorbed⟩

end

end Complex
