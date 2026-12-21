/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalIntegrability
import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalKernelLowerBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!

# A lower bound for the second difference of Onsager's integral at the critical point

For small `t > 0` the symmetric second difference of `ons_freeEnergyIntegral` at `β_c` is bounded
below by `log (1 - sinh² 2t) / 2` plus `(1 / 8π²)` times the double integral of the kernel
`2t² / (2 - cos k₁ - cos k₂ + 2t²)`. Since that integral is at least of order `t² log (1 / t)`,
the bound shows that the pressure is not analytic at `β_c` (`ons_pressure_not_analyticAt`).

## i. Overview

Write `w = 2 - cos k₁ - cos k₂` and `S± = sinh (2β_c ± 2t)`. By `ons_gInt_decompose`,
`g(β_c ± t, k) = (S± - 1)² + S± w`, and `g(β_c, k) = w`. The addition formulas together with
`sinh 2β_c = 1` and `cosh² 2β_c = 2` give `S₊ S₋ = 1 - sinh² 2t` and `S₊ - 1 ≥ sinh 2t ≥ 2t`.
Factoring `g(β_c + t) = S₊ (w + a)` with `a = (S₊ - 1)² / S₊ ≥ 2t²` and bounding
`g(β_c - t) ≥ S₋ w`, the inequality `log x ≥ 1 - 1 / x` yields, wherever `w > 0`,

`log g(β_c + t) + log g(β_c - t) - 2 log g(β_c) ≥ log (1 - sinh² 2t) + 2t² / (w + 2t²)`.

Since `w > 0` off `k₂ = 0` on `[-π, π]`, this holds almost everywhere in `k₂` for every `k₁`.
Integrating first in `k₂` and then in `k₁`, using the integrability and continuity results near
`β_c` from the continuity of the pressure, gives the bound.

## ii. Key results

- `ons_freeEnergyIntegral_secondDifference_ge` : the lower bound for the second difference

## iii. Table of contents

- A. Hyperbolic identities at the critical point
- B. The pointwise inequality
- C. Integrability
- D. The second difference

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149

-/

@[expose] public section

open scoped Real Topology
open MeasureTheory

namespace StatMech.Onsager

/-! ## A. Hyperbolic identities at the critical point -/

private lemma ons_sinh_betaC_add_mul_sinh_betaC_sub (t : ℝ) :
    Real.sinh (2 * (ons_betaC + t)) * Real.sinh (2 * (ons_betaC - t)) =
      1 - Real.sinh (2 * t) ^ 2 := by
  have h1 := Real.cosh_sq (2 * ons_betaC)
  have h2 := Real.cosh_sq (2 * t)
  rw [ons_betaC_sinh] at h1
  rw [mul_add, mul_sub, Real.sinh_add, Real.sinh_sub, ons_betaC_sinh]
  linear_combination h2 - Real.sinh (2 * t) ^ 2 * h1

private lemma ons_two_mul_le_sinh_betaC_add_sub_one {t : ℝ} (ht : 0 ≤ t) :
    2 * t ≤ Real.sinh (2 * (ons_betaC + t)) - 1 := by
  have h1 := Real.one_le_cosh (2 * t)
  have h2 := Real.one_le_cosh (2 * ons_betaC)
  have h3 : 2 * t ≤ Real.sinh (2 * t) := Real.self_le_sinh_iff.2 (by linarith)
  have h4 : 0 ≤ Real.sinh (2 * t) := by linarith
  rw [mul_add, Real.sinh_add, ons_betaC_sinh]
  nlinarith [mul_le_mul_of_nonneg_right h2 h4]

/-! ## B. The pointwise inequality -/

private lemma ons_log_secondDifference_pointwise {t w P M : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (hP : 1 / 2 ≤ P) (hP2 : P ≤ 2) (hM : 0 < M) (hσ : 2 * t ≤ P - 1) :
    Real.log (P * M) + 2 * t ^ 2 / (w + 2 * t ^ 2) ≤
      Real.log ((P - 1) ^ 2 + P * w) + Real.log ((M - 1) ^ 2 + M * w) - 2 * Real.log w := by
  have hPpos : 0 < P := by linarith
  set a := (P - 1) ^ 2 / P with ha_def
  have ha0 : 0 ≤ a := by positivity
  have h4 : (2 * t) ^ 2 ≤ (P - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hσ 2
  have ha : 2 * t ^ 2 ≤ a := by
    rw [ha_def, le_div_iff₀ hPpos]
    nlinarith [sq_nonneg t]
  have hwa : 0 < w + a := by linarith
  have hgp : (P - 1) ^ 2 + P * w = P * (w + a) := by
    rw [ha_def]
    field_simp
    ring
  have hlogp : Real.log ((P - 1) ^ 2 + P * w) = Real.log P + Real.log (w + a) := by
    rw [hgp, Real.log_mul hPpos.ne' hwa.ne']
  have hlogm : Real.log M + Real.log w ≤ Real.log ((M - 1) ^ 2 + M * w) := by
    rw [← Real.log_mul hM.ne' hw.ne']
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (M - 1)])
  have hlogPM : Real.log (P * M) = Real.log P + Real.log M := Real.log_mul hPpos.ne' hM.ne'
  have hkey : a / (w + a) ≤ Real.log (w + a) - Real.log w := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hwa hw)
    rw [Real.log_div hwa.ne' hw.ne'] at h
    have he : 1 - ((w + a) / w)⁻¹ = a / (w + a) := by
      field_simp
      ring
    linarith
  have hmono : 2 * t ^ 2 / (w + 2 * t ^ 2) ≤ a / (w + a) := by
    rw [div_le_div_iff₀ (by positivity) hwa]
    nlinarith
  linarith

/-! ## C. Integrability -/

private lemma ons_intervalIntegrable_log_gInt (beta k1 : ℝ)
    (hslo : (1 / 2 : ℝ) ≤ Real.sinh (2 * beta)) (hshi : Real.sinh (2 * beta) ≤ 2) :
    IntervalIntegrable (fun k2 => Real.log (ons_gInt beta k1 k2)) volume (-π) π := by
  apply ons_intervalIntegrable_criticalLogBound.mono_fun
  · apply Measurable.aestronglyMeasurable
    apply Real.measurable_log.comp
    unfold ons_gInt
    fun_prop
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [volume.ae_ne (0 : ℝ)] with k2 hk20 hk2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ons_criticalLogBound_nonneg k2)]
    have hk2' := Set.uIoc_subset_uIcc hk2
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hk2'
    exact ons_log_gInt_bound beta k1 k2 hslo hshi hk2' hk20

private lemma ons_two_sub_cos_add_pos {k1 k2 : ℝ} (hk2 : k2 ∈ Set.Icc (-π) π) (hk20 : k2 ≠ 0) :
    0 < 2 - Real.cos k1 - Real.cos k2 := by
  have hcos : Real.cos k2 ≠ 1 := by
    intro hc
    exact hk20 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hk2.1, Real.pi_pos])
      (by linarith [hk2.2, Real.pi_pos])).mp hc)
  have := lt_of_le_of_ne (Real.cos_le_one k2) hcos
  linarith [Real.cos_le_one k1]

/-! ## D. The second difference -/

/-- Write $F$ for `ons_freeEnergyIntegral`. For all sufficiently small $t > 0$, the symmetric
second difference $F(\beta_c + t) + F(\beta_c - t) - 2 F(\beta_c)$ at the critical point
$\beta_c$ is at least
$\frac{1}{2} \log (1 - \sinh^2 2t) + \frac{1}{8\pi^2} \int_{-\pi}^{\pi} \int_{-\pi}^{\pi}
\frac{2t^2}{2 - \cos k_1 - \cos k_2 + 2t^2} \, dk_2 \, dk_1$. -/
lemma ons_freeEnergyIntegral_secondDifference_ge :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Real.log (1 - Real.sinh (2 * t) ^ 2) / 2 +
          1 / (8 * π ^ 2) *
            ∫ k₁ in (-π)..π, ∫ k₂ in (-π)..π,
              2 * t ^ 2 / (2 - Real.cos k₁ - Real.cos k₂ + 2 * t ^ 2) ≤
        ons_freeEnergyIntegral (ons_betaC + t) + ons_freeEnergyIntegral (ons_betaC - t) -
          2 * ons_freeEnergyIntegral ons_betaC := by
  have hplus : Filter.Tendsto (fun t : ℝ => ons_betaC + t) (𝓝[>] 0) (𝓝 ons_betaC) := by
    have h : Filter.Tendsto (fun t : ℝ => ons_betaC + t) (𝓝 0) (𝓝 (ons_betaC + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hminus : Filter.Tendsto (fun t : ℝ => ons_betaC - t) (𝓝[>] 0) (𝓝 ons_betaC) := by
    have h : Filter.Tendsto (fun t : ℝ => ons_betaC - t) (𝓝 0) (𝓝 (ons_betaC - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hplus.eventually ons_eventually_sinh_bounds,
    hminus.eventually ons_eventually_sinh_bounds] with t ht hp hm
  have ht0 : 0 < t := ht
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  have hc : (1 / 2 : ℝ) ≤ Real.sinh (2 * ons_betaC) ∧ Real.sinh (2 * ons_betaC) ≤ 2 := by
    rw [ons_betaC_sinh]
    norm_num
  have hKcont : Continuous (Function.uncurry fun k1 k2 : ℝ =>
      2 * t ^ 2 / (2 - Real.cos k1 - Real.cos k2 + 2 * t ^ 2)) :=
    ons_criticalKernel_continuous (2 * t ^ 2) (by positivity)
  have hGcont : Continuous (fun k1 : ℝ => ∫ k2 in (-π)..π,
      2 * t ^ 2 / (2 - Real.cos k1 - Real.cos k2 + 2 * t ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKcont _ _
  have hconstI : IntervalIntegrable (fun _ : ℝ => Real.log (1 - Real.sinh (2 * t) ^ 2))
      volume (-π) π := intervalIntegrable_const
  have hconstI' : IntervalIntegrable
      (fun _ : ℝ => (π - -π) * Real.log (1 - Real.sinh (2 * t) ^ 2)) volume (-π) π :=
    intervalIntegrable_const
  -- the inner inequality
  have hinner : ∀ k1 : ℝ,
      (π - -π) * Real.log (1 - Real.sinh (2 * t) ^ 2) +
          ∫ k2 in (-π)..π, 2 * t ^ 2 / (2 - Real.cos k1 - Real.cos k2 + 2 * t ^ 2) ≤
        (∫ k2 in (-π)..π, Real.log (ons_gInt (ons_betaC + t) k1 k2)) +
          (∫ k2 in (-π)..π, Real.log (ons_gInt (ons_betaC - t) k1 k2)) -
            2 * ∫ k2 in (-π)..π, Real.log (ons_gInt ons_betaC k1 k2) := by
    intro k1
    have hKint : IntervalIntegrable
        (fun k2 => 2 * t ^ 2 / (2 - Real.cos k1 - Real.cos k2 + 2 * t ^ 2)) volume (-π) π :=
      (hKcont.comp (Continuous.prodMk_right k1)).intervalIntegrable _ _
    have hpi := ons_intervalIntegrable_log_gInt (ons_betaC + t) k1 hp.1 hp.2
    have hmi := ons_intervalIntegrable_log_gInt (ons_betaC - t) k1 hm.1 hm.2
    have hci := ons_intervalIntegrable_log_gInt ons_betaC k1 hc.1 hc.2
    have hle := intervalIntegral.integral_mono_ae_restrict hab
      (hconstI.add hKint) ((hpi.add hmi).sub (hci.const_mul 2)) (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [volume.ae_ne (0 : ℝ)] with k2 hk20 hk2
        have hw := ons_two_sub_cos_add_pos (k1 := k1) hk2 hk20
        have h := ons_log_secondDifference_pointwise (M := Real.sinh (2 * (ons_betaC - t)))
          ht0.le hw hp.1 hp.2 (by linarith [hm.1]) (ons_two_mul_le_sinh_betaC_add_sub_one ht0.le)
        rw [ons_sinh_betaC_add_mul_sinh_betaC_sub] at h
        rw [ons_gInt_betaC, ons_gInt_decompose (ons_betaC + t),
          ons_gInt_decompose (ons_betaC - t)]
        linarith)
    rw [intervalIntegral.integral_add hconstI hKint,
      intervalIntegral.integral_sub (hpi.add hmi) (hci.const_mul 2),
      intervalIntegral.integral_add hpi hmi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle
  -- the outer inequality
  have hFp := (ons_inner_integral_continuous_near_betaC _ hp.1 hp.2).intervalIntegrable
    (μ := volume) (-π) π
  have hFm := (ons_inner_integral_continuous_near_betaC _ hm.1 hm.2).intervalIntegrable
    (μ := volume) (-π) π
  have hFc := (ons_inner_integral_continuous_near_betaC _ hc.1 hc.2).intervalIntegrable
    (μ := volume) (-π) π
  have hout := intervalIntegral.integral_mono_on hab
    (hconstI'.add (hGcont.intervalIntegrable _ _))
    ((hFp.add hFm).sub (hFc.const_mul 2)) (fun k1 _ => hinner k1)
  rw [intervalIntegral.integral_add hconstI' (hGcont.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hFp.add hFm) (hFc.const_mul 2),
    intervalIntegral.integral_add hFp hFm,
    intervalIntegral.integral_const_mul (2 : ℝ)
      (fun k1 => ∫ k2 in (-π)..π, Real.log (ons_gInt ons_betaC k1 k2)),
    intervalIntegral.integral_const, smul_eq_mul] at hout
  have hpos : 0 ≤ 1 / (8 * π ^ 2) := by positivity
  have key := mul_le_mul_of_nonneg_left hout hpos
  rw [mul_add] at key
  have hconst : 1 / (8 * π ^ 2) * ((π - -π) * ((π - -π) * Real.log (1 - Real.sinh (2 * t) ^ 2)))
      = Real.log (1 - Real.sinh (2 * t) ^ 2) / 2 := by
    field_simp
    ring
  unfold ons_freeEnergyIntegral
  rw [hconst] at key
  linear_combination key

end StatMech.Onsager
