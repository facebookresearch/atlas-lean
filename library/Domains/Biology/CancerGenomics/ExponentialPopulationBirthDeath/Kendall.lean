/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.GeneratingFunction
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# The population size distribution

Kendall's generating function solves the backward integral equation.
The one-sided renewal bound with zero forcing proves uniqueness. Values
at a sequence of reciprocal arguments then determine all coefficients.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a b d t z : ℝ} {u : PMF ℕ}

/-- The rational function summed by
`MathlibExt.Probability.LinearBirthDeath.hasSum_prob_mul_pow_of_ne`
for unequal nonnegative rates, nonnegative time, and `|z| ≤ 1`. -/
@[expose] public noncomputable def kendallGF (b d z t : ℝ) : ℝ :=
  1 - (b - d) * exp ((b - d) * t) * (1 - z) /
    (b * (1 - z) * exp ((b - d) * t) + b * z - d)

private lemma den_pos (hd : 0 ≤ d) (hdb : d < b) (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < b * (1 - z) * exp ((b - d) * t) + b * z - d := by
  have h := le_mul_of_one_le_right (mul_nonneg (hd.trans hdb.le) (sub_nonneg.mpr hz.2))
    (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hdb.le) ht))
  linarith

private lemma kendall_mem (hd : 0 ≤ d) (hdb : d < b) (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    kendallGF b d z t ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := den_pos hd hdb hz ht
  have hn := sub_nonneg.mpr hz.2
  have hr := sub_pos.mpr hdb
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr ?_), sub_le_self _ (by positivity)⟩
  have h := mul_nonneg (mul_nonneg hd hn)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le ht)))
  linarith only [h, mul_nonneg hr.le hz.1]

private lemma kendall_deriv (hd : 0 ≤ d) (hdb : d < b) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    HasDerivAt (kendallGF b d z)
      (d - (b + d) * kendallGF b d z t + b * kendallGF b d z t ^ 2) t := by
  have hp := (den_pos hd hdb hz ht).ne'
  have hE := ((hasDerivAt_id' t).const_mul (b - d)).exp
  have h₁ := (hE.const_mul (b - d)).mul_const (1 - z)
  have h₂ := ((hE.const_mul (b * (1 - z))).add_const (b * z)).sub_const d
  convert (h₁.div h₂ hp).const_sub 1 using 1
  · rfl
  unfold kendallGF
  set D := b * (1 - z) * exp ((b - d) * t) + b * z - d
  field_simp [hp]
  unfold D
  ring

private lemma kendall_equation (hd : 0 ≤ d) (hdb : d < b) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) :
    exp ((b + d) * t) * kendallGF b d z t = z + ∫ x in (0 : ℝ)..t,
      exp ((b + d) * x) * (d + b * kendallGF b d z x ^ 2) := by
  have he : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun x ↦ exp ((b + d) * x) * kendallGF b d z x)
      (exp ((b + d) * x) * (d + b * kendallGF b d z x ^ 2)) x := by
    rw [Set.uIcc_of_le ht]
    intro x hx
    convert (((hasDerivAt_id' x).const_mul (b + d)).exp.mul
      (kendall_deriv hd hdb hz hx.1)) using 1
    ring
  have hc : ContinuousOn (kendallGF b d z) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact fun x hx ↦ (kendall_deriv hd hdb hz hx.1).continuousAt.continuousWithinAt
  have h₀ : kendallGF b d z 0 = z := by
    simp only [kendallGF, mul_zero, exp_zero, mul_one,
      show b * (1 - z) + b * z - d = b - d by ring]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hdb.ne'), sub_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    (ContinuousOn.intervalIntegrable (by fun_prop)), h₀, mul_zero, exp_zero, one_mul]
  ring

private lemma gf_unique {f g : ℝ → ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hdb : d < b)
    (hab : b + d = a) (ht : 0 ≤ t) (hf : Measurable f) (hg : ContinuousOn g (Set.Ici 0))
    (hF : ∀ x ≥ 0, f x ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ x ≥ 0, g x ∈ Set.Icc (0 : ℝ) 1)
    (ef : ∀ s ≥ 0, exp (a * s) * f s = z + ∫ x in (0 : ℝ)..s, exp (a * x) * (d + b * f x ^ 2))
    (eg : ∀ s ≥ 0, exp (a * s) * g s = z + ∫ x in (0 : ℝ)..s, exp (a * x) * (d + b * g x ^ 2)) :
    f t = g t := by
  let D (s : ℝ) := |f s - g s|
  have hb := hd.trans hdb.le
  have hi {s : ℝ} (hs : 0 ≤ s) :
      IntervalIntegrable D volume 0 s ∧
      IntervalIntegrable (fun x ↦ exp (a * x) * (d + b * f x ^ 2)) volume 0 s ∧
      IntervalIntegrable (fun x ↦ exp (a * x) * (d + b * g x ^ 2)) volume 0 s := by
    have hc := hg.mono (show Set.uIcc 0 s ⊆ Set.Ici 0 by
      rw [Set.uIcc_of_le hs]; exact Set.Icc_subset_Ici_self)
    have hfi : ∀ n : ℕ, IntervalIntegrable (fun x ↦ f x ^ n) volume 0 s := by
      intro n
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (hf.pow_const n).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hF x hx.1.le).1 _)]
      exact pow_le_one₀ (hF x hx.1.le).1 (hF x hx.1.le).2
    have hf₁ : IntervalIntegrable f volume 0 s := by simpa using hfi 1
    refine ⟨(hf₁.sub (hc.intervalIntegrable ..)).abs, ?_, ContinuousOn.intervalIntegrable
      (by fun_prop)⟩
    exact (intervalIntegrable_const.add ((hfi 2).const_mul _)).continuousOn_mul (by fun_prop)
  have hle (s : ℝ) (hs : 0 ≤ s) : D s ≤ 0 + renewal a (b - d) D s := by
    rw [zero_add, renewal, show a + (b - d) = 2 * b by linarith, mul_comm (2 * b),
      mul_assoc, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _), mul_comm, ←
      intervalIntegral.integral_const_mul]
    unfold D
    rw [← abs_of_pos (exp_pos (a * s)), ← abs_mul, mul_sub, ef s hs, eg s hs,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi hs).2.1 (hi hs).2.2,
      intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs, ← Real.norm_eq_abs]
    have hint : IntervalIntegrable (fun x ↦ 2 * b * (exp (a * x) * D x)) volume 0 s :=
      ((hi hs).1.continuousOn_mul (by fun_prop)).const_mul _
    apply norm_integral_le_of_norm_le hint.1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hf' := hF x hx.1.le
    have hg' := hG x hx.1.le
    rw [Real.norm_eq_abs, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, sq_sub_sq,
      abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hb,
      abs_of_nonneg (add_nonneg hf'.1 hg'.1)]
    calc
      _ ≤ exp (a * x) * (b * (2 * |f x - g x|)) := by gcongr; linarith [hf'.2, hg'.2]
      _ = _ := by ring
  have h0 := renewal_bound ha (sub_pos.mpr hdb) le_rfl ht (hi ht).1 hle
  simpa [D, abs_nonpos_iff, sub_eq_zero] using h0

/-- For binary offspring, the sum of the individual birth and death rates is
the lifetime rate. -/
public theorem rates_add (hu : u 0 + u 2 = 1) (a : ℝ) :
    a * (u 2).toReal + a * (u 0).toReal = a := by
  have he := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (u.apply_ne_top _) (u.apply_ne_top _), ENNReal.toReal_one] at he
  rw [← mul_add, add_comm, he, mul_one]

/-- For a positive lifetime rate and supercritical binary law the population
generating function at `t ≥ 0` and `z ∈ [0,1]` is Kendall's rational function. -/
public theorem generating_eq_kendall (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    generating a u z t = kendallGF (a * (u 2).toReal) (a * (u 0).toReal) z t := by
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  refine gf_unique ha hd hdb (rates_add hu a) ht (measurable_generating ..)
    (fun _ hx ↦ (kendall_deriv hd hdb hz hx).continuousAt.continuousWithinAt)
    (fun x _ ↦ generating_mem a u hz x) (fun _ hx ↦ kendall_mem hd hdb hz hx)
    (fun _ hx ↦ generating_equation ha hu hz hx) (fun s hs ↦ ?_)
  simpa only [rates_add hu a] using kendall_equation hd hdb hz hs

private lemma generating_tsum (a t : ℝ) (u : PMF ℕ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    generating a u z t = ∑' n, sizeProb a u t n * z ^ n := by
  let N (ω : Noise) := popSize a ω t
  have hm : Measurable N := (measurable_popSize a).comp (measurable_const.prodMk measurable_id)
  let μ := (noiseLaw u).map N
  have hi : Integrable (fun n : ℕ ↦ z ^ n) μ := by
    let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
      inferInstance
    exact (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
        exact pow_le_one₀ hz.1 hz.2)
  rw [generating, ← integral_map hm.aemeasurable hi.aestronglyMeasurable, integral_countable hi]
  apply tsum_congr
  intro n
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hm (measurableSet_singleton _)]
  rfl

/-- For nonnegative times and a supercritical binary law at positive lifetime
rate, the population has Kendall's size probabilities with birth and death
rates `a u₂` and `a u₀`. Coefficients are identified by
`coeff_eq_of_tsum_eq_on_inv_nat_add_two`. -/
public theorem sizeProb_eq_kendall (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2)
    (ht : 0 ≤ t) :
    sizeProb a u t = MathlibExt.Probability.LinearBirthDeath.prob
      (a * (u 2).toReal) (a * (u 0).toReal) t := by
  have hd : 0 ≤ a * (u 0).toReal := by positivity
  have hdb := mul_lt_mul_of_pos_left
    ((ENNReal.toReal_lt_toReal (u.apply_ne_top _) (u.apply_ne_top _)).mpr hlt) ha
  have hb := hd.trans hdb.le
  funext m
  refine
    MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted.coeff_eq_of_tsum_eq_on_inv_nat_add_two
    _ _ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun k ↦ ?_) m
  · refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun n ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ sizeProb a u t n from measureReal_nonneg)]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) measureReal_le_one
  · exact (MathlibExt.Probability.LinearBirthDeath.hasSum_prob_mul_pow_of_ne hb hd ht
      hdb.ne' hx.le).summable
  · have hk : (1 : ℝ) / (k + 2) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hk' := MathlibExt.Probability.LinearBirthDeath.hasSum_prob_mul_pow_of_ne hb hd ht
      hdb.ne' ((abs_of_nonneg hk.1).trans_le hk.2)
    rw [← generating_tsum a t u hk, generating_eq_kendall ha hu hlt hk ht]
    exact hk'.tsum_eq.symm

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
