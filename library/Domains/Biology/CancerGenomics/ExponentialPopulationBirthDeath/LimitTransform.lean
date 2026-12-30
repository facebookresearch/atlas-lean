/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Extinction
public import Mathlib.Probability.ConditionalProbability
import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
import Mathlib.Tactic

/-!
# The Laplace transform of the limiting population

Evaluate the population generating function at an argument tending to
one. Almost sure convergence and bounded convergence identify the limit
of those values. The contribution from extinction is a constant because
the population limit is zero there.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a b d s : ℝ} {u : PMF ℕ}

private lemma transform_asymptotic (hd : 0 ≤ d) (hdb : d < b) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun t ↦ kendallGF b d (exp (-(s * exp (-((b - d) * t))))) t) atTop
      (𝓝 (d / b + (1 - d / b) * ((1 - d / b) / (1 - d / b + s)))) := by
  let x := fun t ↦ exp (-((b - d) * t))
  have ht : Tendsto x atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hdb))
  have ht' : Tendsto x atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun t ↦ (exp_pos _).ne'⟩
  let f := fun y : ℝ ↦ 1 - exp (-(s * y))
  have hf : HasDerivAt f s 0 := by
    simpa [f] using ((((hasDerivAt_id' (0 : ℝ)).const_mul s).neg.exp).const_sub 1)
  have hlim : Tendsto (fun t ↦ (1 - exp (-(s * x t))) * exp ((b - d) * t)) atTop (𝓝 s) := by
    simpa only [Function.comp_def, zero_add, f, mul_zero, neg_zero, exp_zero, sub_self,
      sub_zero, smul_eq_mul, inv_mul_eq_div, x, exp_neg, inv_one, div_inv_eq_mul] using
      hf.tendsto_slope_zero.comp ht'
  have hz : Tendsto (fun t ↦ exp (-(s * x t))) atTop (𝓝 1) := by
    simpa only [mul_zero, neg_zero, exp_zero] using (ht.const_mul s).neg.rexp
  have hb := hd.trans_lt hdb
  have hp : 0 < b * s + b * 1 - d := by linarith [mul_nonneg hb.le hs]
  have H := (((hlim.const_mul (b - d)).div (((hlim.const_mul b).add
    (hz.const_mul b)).sub_const d) hp.ne').const_sub 1)
  have he : 1 - (b - d) * s / (b * s + b * 1 - d) =
      d / b + (1 - d / b) * ((1 - d / b) / (1 - d / b + s)) := by
    rw [show 1 - d / b = (b - d) / b by rw [sub_div, div_self hb.ne'],
      show (b - d) / b + s = (b * s + b * 1 - d) / b by field_simp; ring]
    set D := b * s + b * 1 - d
    field_simp
    unfold D
    ring
  rw [he] at H
  refine H.congr' (Eventually.of_forall fun t ↦ ?_)
  unfold kendallGF x
  simp only [Pi.div_apply]
  ring_nf

/-- For `s ≥ 0`, positive lifetime rate and supercritical binary law, the
Laplace transform of the martingale limit is the mixture of the extinction
atom and an exponential transform. -/
public theorem limit_transform (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) (hs : 0 ≤ s) :
    (∫ ω, exp (-(s * martingaleLimit a u ω)) ∂noiseLaw u) =
      (u 0).toReal / (u 2).toReal + (1 - (u 0).toReal / (u 2).toReal) *
        ((1 - (u 0).toReal / (u 2).toReal) / (1 - (u 0).toReal / (u 2).toReal + s)) := by
  let r := growthRate a u
  let F := fun (t : ℝ) (ω : Noise) ↦ exp (-(s * (exp (-(r * t)) * popSize a ω t)))
  have hm (t : ℝ) : Measurable (F t) := Measurable.of_discrete.comp
    (g := fun n : ℕ ↦ exp (-(s * (exp (-(r * t)) * n))))
    ((measurable_popSize a).comp (measurable_const.prodMk measurable_id))
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := noiseLaw u) (l := atTop)
    (F := F) (f := fun ω ↦ exp (-(s * martingaleLimit a u ω))) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
      unfold F
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]
      positivity) (integrable_const _)
    ((population_limit ha hu hlt).mono fun _ h ↦ (h.2.2.const_mul s).neg.rexp)
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  have hk := transform_asymptotic hd hdb s hs
  simp only [mul_div_mul_left _ _ ha.ne', ← growthRate_binary hu] at hk
  apply tendsto_nhds_unique hi
  refine hk.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hz : exp (-(s * exp (-(r * t)))) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  rw [← generating_eq_kendall ha hu hlt hz ht, generating]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [F]
  rw [← exp_nat_mul]
  congr 1
  ring

/-- If the two-offspring mass exceeds the zero-offspring mass, then one minus
the ratio of the latter to the former is positive by
`TumorSiteFrequencySpectrum.BirthDeathParams.survivalProb_mem_Ioc`. -/
public lemma survival_pos (hlt : u 0 < u 2) : 0 < 1 - (u 0).toReal / (u 2).toReal := by
  have h := (ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt
  exact (TumorSiteFrequencySpectrum.BirthDeathParams.survivalProb_mem_Ioc
    ⟨_, _, ENNReal.toReal_nonneg, h⟩).1

/-- For positive lifetime rate and supercritical binary offspring, the survival
event has probability one minus the ratio of the two offspring masses. -/
public lemma survival_real (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    (noiseLaw u).real {ω | Survives a ω} = 1 - (u 0).toReal / (u 2).toReal := by
  have he := measureReal_compl (μ := noiseLaw u) (measurableSet_survives a)
  rw [probReal_univ] at he
  rw [← extinction ha hu hlt, show {ω | ¬Survives a ω} = {ω | Survives a ω}ᶜ from rfl,
    he, sub_sub_cancel]

/-- Under positive lifetime rate and supercritical binary offspring, conditioning
on survival removes the atom at zero from the transform at every `s ≥ 0`. -/
public theorem conditional_transform (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2)
    (hs : 0 ≤ s) :
    (∫ ω, exp (-(s * martingaleLimit a u ω)) ∂(noiseLaw u)[|{ω | Survives a ω}]) =
      (1 - (u 0).toReal / (u 2).toReal) / (1 - (u 0).toReal / (u 2).toReal + s) := by
  let f (ω : Noise) := exp (-(s * martingaleLimit a u ω))
  let S := {ω | Survives a ω}
  have hi : Integrable f (noiseLaw u) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact ((aemeasurable_const.mul (aemeasurable_limit ha hu hlt)).neg.exp).aestronglyMeasurable
    · filter_upwards [population_limit ha hu hlt] with ω hw
      exact (Real.norm_eq_abs _).trans_le ((abs_of_pos (exp_pos _)).trans_le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hw.2.1))))
  have he : (∫ ω in Sᶜ, f ω ∂noiseLaw u) = (u 0).toReal / (u 2).toReal := by
    have h : Set.EqOn f (fun _ ↦ (1 : ℝ)) Sᶜ := by
      intro ω hw
      simp [f, limit_of_extinction (show ¬ Survives a ω from hw)]
    rw [setIntegral_congr_fun (measurableSet_survives a).compl h, setIntegral_const,
      smul_eq_mul, mul_one]
    exact extinction ha hu hlt
  have hl := integral_add_compl (measurableSet_survives a) hi
  rw [he, show (∫ ω, f ω ∂noiseLaw u) = _ from limit_transform ha hu hlt hs,
    add_comm _ ((u 0).toReal / (u 2).toReal)] at hl
  have hS := add_left_cancel hl
  change (∫ ω, f ω ∂(noiseLaw u)[|{ω | Survives a ω}]) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, hS,
    ← measureReal_def, survival_real ha hu hlt, inv_mul_cancel_left₀ (survival_pos hlt).ne']

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
