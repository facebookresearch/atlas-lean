/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.ObrienFlemingSpending
public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.AlphaSpending
import MathlibExt.InformationTheory.NormalTailMillsSandwich
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Validity and early-look conservatism of O'Brien–Fleming spending

For a significance level $\alpha \in (0, 1)$, the two-sided O'Brien–Fleming-type
alpha-spending function $\alpha^*_{\mathrm{OF}}(t) = 2 - 2\,\Phi(z_{\alpha/2}/\sqrt{t})$ is a
continuous, strictly increasing alpha-spending function on $[0, 1]$. It vanishes faster than
every power of $t$ as $t \to 0^+$, and near $t = 0$ it spends strictly less than the linear
function $\alpha t$, which in turn spends strictly less than the Pocock-type function
$\alpha \log(1 + (e - 1)t)$.

## References

* K. K. G. Lan and D. L. DeMets, *Discrete sequential boundaries for clinical trials*,
  Biometrika 70(3) (1983), 659–663, Section 3 (not read; unverified),
  <https://doi.org/10.1093/biomet/70.3.659>.
* C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical
  Trials*, Chapman & Hall/CRC (2000), Chapter 7 (not read; unverified),
  <https://doi.org/10.1201/9780367805326>.
-/

public section

open Filter MeasureTheory Topology ProbabilityTheory

namespace MathlibExt.Probability.Statistics.MultipleTesting

/-- **Validity and early-look conservatism of O'Brien–Fleming spending.** Let $\alpha \in (0, 1)$,
let $\Phi$ be the standard normal distribution function, let
$z_{\alpha/2} = \Phi^{-1}(1 - \alpha/2)$, let $\alpha^*_{\mathrm{OF}}$ be the two-sided
O'Brien–Fleming alpha-spending function, so that $\alpha^*_{\mathrm{OF}}(0) = 0$ and
$\alpha^*_{\mathrm{OF}}(t) = 2 - 2\,\Phi(z_{\alpha/2}/\sqrt{t})$ for $0 < t \le 1$, and let
$\alpha^*_{\mathrm{P}}(t) = \alpha \log(1 + (e - 1)t)$ be the Pocock-type spending function.
Then:

1. $\alpha^*_{\mathrm{OF}}$ is continuous and strictly increasing on $[0, 1]$, with
   $\alpha^*_{\mathrm{OF}}(0) = 0$ and $\alpha^*_{\mathrm{OF}}(1) = \alpha$, so it is an
   alpha-spending function for level $\alpha$;
2. for every real $m > 0$, $t^{-m}\,\alpha^*_{\mathrm{OF}}(t) \to 0$ as $t \to 0^+$, and for
   every $t \in (0, 1]$,
   $\alpha^*_{\mathrm{OF}}(t) \le \sqrt{2/\pi}\,(\sqrt{t}/z_{\alpha/2})\,e^{-z_{\alpha/2}^2/(2t)}$;
3. there is $t_0 \in (0, 1)$ such that
   $\alpha^*_{\mathrm{OF}}(t) < \alpha t < \alpha^*_{\mathrm{P}}(t)$ for every $t \in (0, t_0)$.

The bound in part 2 is the upper half of the normal tail bound
`InformationTheory.normal_tail_mills_sandwich`, $1 - \Phi(u) \le \varphi(u)/u$ for $u > 0$ with
$\varphi$ the standard normal density, at $u = z_{\alpha/2}/\sqrt{t}$.

Sources: K. K. G. Lan and D. L. DeMets, *Discrete sequential boundaries for clinical trials*,
Biometrika 70(3) (1983), 659–663, Section 3 (not read; unverified),
<https://doi.org/10.1093/biomet/70.3.659>; C. Jennison and B. W. Turnbull, *Group Sequential
Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapter 7 (not read;
unverified), <https://doi.org/10.1201/9780367805326>. The proof is derived here. -/
theorem obrienFlemingSpending_valid_and_conservative {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let f := (obrienFlemingSpending false α hα).1
    let z := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
    (ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = α ∧
        IsAlphaSpendingFunction α f) ∧
      (∀ m : ℝ, 0 < m → Tendsto (fun t => t ^ (-m) * f t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        f t ≤ Real.sqrt (2 / Real.pi) * (Real.sqrt t / z) * Real.exp (-z ^ 2 / (2 * t))) ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
        f t < α * t ∧ α * t < pocockSpending α t := by
  intro f z
  have hspec := (obrienFlemingSpending false α hα).2
  simp only [Bool.false_eq_true, ite_false] at hspec
  obtain ⟨hf0, hft⟩ := hspec
  replace hf0 : f 0 = 0 := hf0
  set Φ := cdf (gaussianReal 0 1) with hΦ
  have hformula (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      f t = 2 - 2 * Φ (z / Real.sqrt t) := hft t ht
  have hz : 0 < z := cdfQuantile_gaussianReal_pos ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hΦz : Φ z = 1 - α / 2 :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hmono : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hΦlt (x : ℝ) : Φ x < 1 := (hmono (lt_add_one x)).trans_le (cdf_le_one _ _)
  have hf1 : f 1 = α := by
    rw [hformula 1 ⟨one_pos, le_rfl⟩, Real.sqrt_one, div_one, hΦz]
    ring
  -- The tail bound at `u = z / √t`.
  have htail (t : ℝ) (ht : 0 < t) :
      2 - 2 * Φ (z / Real.sqrt t) ≤
        Real.sqrt (2 / Real.pi) * (Real.sqrt t / z) * Real.exp (-z ^ 2 / (2 * t)) := by
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hu : 0 < z / Real.sqrt t := div_pos hz hst
    have h := (InformationTheory.normal_tail_mills_sandwich.1 (z / Real.sqrt t) hu).2
    beta_reduce at h
    have hQ : (gaussianReal 0 1).real (Set.Ioi (z / Real.sqrt t)) = 1 - Φ (z / Real.sqrt t) := by
      rw [hΦ, cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    have hpdf : gaussianPDFReal 0 1 (z / Real.sqrt t) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / (2 * t)) := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      congr 2
      rw [div_pow, Real.sq_sqrt ht.le]
      ring
    have hsq : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      field_simp
      linarith
    rw [hQ, hpdf] at h
    rw [hsq]
    have hdiv : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / (2 * t)) / (z / Real.sqrt t) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t / z) * Real.exp (-z ^ 2 / (2 * t)) := by
      field_simp
    linarith
  have hnonneg (t : ℝ) : 0 ≤ 2 - 2 * Φ (z / Real.sqrt t) := by
    linarith [hΦlt (z / Real.sqrt t)]
  have hbound (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      f t ≤ Real.sqrt (2 / Real.pi) * (Real.sqrt t / z) * Real.exp (-z ^ 2 / (2 * t)) := by
    rw [hformula t ht]
    exact htail t ht.1
  -- Strict monotonicity on `[0, 1]`.
  have hstrict : StrictMonoOn f (Set.Icc 0 1) := by
    intro a ha b hb hab
    have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
    rw [hformula b ⟨hb0, hb.2⟩]
    rcases ha.1.eq_or_lt with h0 | ha0
    · rw [← h0, hf0]
      linarith [hΦlt (z / Real.sqrt b)]
    · rw [hformula a ⟨ha0, ha.2⟩]
      have hlt : z / Real.sqrt b < z / Real.sqrt a :=
        div_lt_div_of_pos_left hz (Real.sqrt_pos.mpr ha0) (Real.sqrt_lt_sqrt ha0.le hab)
      linarith [hmono hlt]
  -- Continuity on `[0, 1]`.
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | ht0
    · -- At `t = 0` the function is squeezed between `0` and `C √t`.
      rw [← h0]
      have hup : Tendsto (fun s => Real.sqrt (2 / Real.pi) / z * Real.sqrt s)
          (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto 0).const_mul
          (Real.sqrt (2 / Real.pi) / z)).mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
        simpa using this
      have hzero : ContinuousWithinAt f (Set.Icc 0 1) 0 := by
        rw [ContinuousWithinAt, hf0]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rcases hs.1.eq_or_lt with hs0 | hs0
          · rw [← hs0, hf0]
          · rw [hformula s ⟨hs0, hs.2⟩]
            exact hnonneg s
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rcases hs.1.eq_or_lt with hs0 | hs0
          · rw [← hs0, hf0, Real.sqrt_zero, mul_zero]
          · calc f s ≤ Real.sqrt (2 / Real.pi) * (Real.sqrt s / z) *
                  Real.exp (-z ^ 2 / (2 * s)) := hbound s ⟨hs0, hs.2⟩
              _ ≤ Real.sqrt (2 / Real.pi) * (Real.sqrt s / z) * 1 := by
                  refine mul_le_mul_of_nonneg_left ?_ ?_
                  · exact Real.exp_le_one_iff.mpr
                      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
                  · exact mul_nonneg (Real.sqrt_nonneg _)
                      (div_nonneg (Real.sqrt_nonneg _) hz.le)
              _ = Real.sqrt (2 / Real.pi) / z * Real.sqrt s := by ring
      exact hzero
    · -- Away from `0` the function is given by the formula, which is continuous there.
      have hF : ContinuousAt (fun s => 2 - 2 * Φ (z / Real.sqrt s)) t := by
        have hΦc : Continuous Φ := continuous_cdf_gaussianReal 0 one_ne_zero
        have hs : ContinuousAt (fun s => z / Real.sqrt s) t :=
          continuousAt_const.div Real.continuous_sqrt.continuousAt
            (Real.sqrt_pos.mpr ht0).ne'
        exact continuousAt_const.sub (continuousAt_const.mul (hΦc.continuousAt.comp hs))
      refine hF.continuousWithinAt.congr_of_eventuallyEq ?_ (hformula t ⟨ht0, ht.2⟩)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds ht0)] with s hs hs0
      exact hformula s ⟨hs0, hs.2⟩
  -- Vanishing faster than every power.
  have hvanish (m : ℝ) (_hm : 0 < m) :
      Tendsto (fun t => t ^ (-m) * f t) (𝓝[>] 0) (𝓝 0) := by
    have hb : 0 < z ^ 2 / 2 := by positivity
    have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m - 1 / 2) (z ^ 2 / 2) hb).comp
      tendsto_inv_nhdsGT_zero).const_mul (Real.sqrt (2 / Real.pi) / z)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      rw [hformula t ⟨ht.1, ht.2.le⟩]
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (hnonneg t)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have ht0 := ht.1
      calc t ^ (-m) * f t ≤ t ^ (-m) * (Real.sqrt (2 / Real.pi) * (Real.sqrt t / z) *
            Real.exp (-z ^ 2 / (2 * t))) :=
            mul_le_mul_of_nonneg_left (hbound t ⟨ht0, ht.2.le⟩) (Real.rpow_nonneg ht0.le _)
        _ = Real.sqrt (2 / Real.pi) / z * ((t⁻¹) ^ (m - 1 / 2) *
            Real.exp (-(z ^ 2 / 2) * t⁻¹)) := by
            have hpow : t ^ (-m) * Real.sqrt t = (t⁻¹) ^ (m - 1 / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, Real.inv_rpow ht0.le,
                ← Real.rpow_neg ht0.le]
              congr 1
              ring
            have hexp : -z ^ 2 / (2 * t) = -(z ^ 2 / 2) * t⁻¹ := by
              field_simp
            rw [hexp, ← hpow]
            ring
        _ = _ := rfl
  -- Early-look conservatism.
  have hconserv : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      f t < α * t ∧ α * t < pocockSpending α t := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-1 : ℝ) * f t < α :=
      (hvanish 1 one_pos).eventually (gt_mem_nhds hα.1)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    refine ⟨min u (1 / 2), ⟨lt_min hu (by norm_num), by
      linarith [min_le_right u (1 / 2)]⟩, fun t ht => ⟨?_, ?_⟩⟩
    · have htu : t ∈ Set.Ioo (0 : ℝ) u := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have h := hsub htu
      simp only [Set.mem_ofPred_eq, Real.rpow_neg_one] at h
      rw [inv_mul_lt_iff₀ ht.1] at h
      linarith
    · have ht1 : t < 1 := by linarith [ht.2, min_le_right u (1 / 2)]
      have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hpos : 0 < 1 + (Real.exp 1 - 1) * t := by nlinarith [ht.1]
      have hconv := strictConvexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
        one_ne_zero ht.1 (sub_pos.mpr ht1) (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
      have hlog : t < Real.log (1 + (Real.exp 1 - 1) * t) :=
        (Real.lt_log_iff_exp_lt hpos).mpr (by linarith)
      unfold pocockSpending
      exact mul_lt_mul_of_pos_left hlog hα.1
  exact ⟨⟨hcont, hstrict, hf0, hf1, ⟨hf0, hstrict.monotoneOn, hf1.le⟩⟩, hvanish, hbound,
    hconserv⟩

end MathlibExt.Probability.Statistics.MultipleTesting
