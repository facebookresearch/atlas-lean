/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ImmunityAgeReinfection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Survival.CoxHazard

/-!
# Bifurcation in the immunity-age reinfection model

At the critical reinfection scale, endemic equilibria near the disease-free state lie on a
branch parametrized by the latent population. The branch slopes toward smaller reinfection
scales when the bifurcation coefficient is positive and toward larger scales when it is negative.

## References

* [S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against
  emerging infectious diseases* (Applied Mathematics Letters 158, 109241)][jing2024backward]
  (not read; unverified).
* [S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity against
  emerging infectious diseases* (preprint, Theorem 1.1, eq. (3) and §2)][jing2024backwardpreprint].
-/

namespace WantedExt.Biology.Epidemiology.ImmunityAgeReinfectionBifurcationWanted

open Domains.Biology.Epidemiology.ImmunityAgeReinfection MeasureTheory Filter Set Real
open scoped Topology ENNReal

variable {p : Params}

-- Extend the monotone profile constantly to the left of the age domain.
private noncomputable def profile (p : Params) (t : ℝ) := p.βr0 (max t 0)

private theorem profile_mono (hp : p.Admissible) : Monotone (profile p) :=
  fun _ _ hab => hp.βr0_monotoneOn (le_max_right ..) (le_max_right ..) (max_le_max_right _ hab)

private noncomputable def primitive (p : Params) (t : ℝ) := ∫ h in (0 : ℝ)..t, profile p h

private theorem primitive_cont (hp : p.Admissible) : Continuous (primitive p) :=
  intervalIntegral.continuous_primitive (fun _ _ => (profile_mono hp).intervalIntegrable ..) 0

private theorem primitive_eq {t : ℝ} (ht : 0 ≤ t) :
    primitive p t = ∫ h in (0 : ℝ)..t, p.βr0 h := by
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le ht] at hh
  simp [profile, max_eq_left hh.1]

private theorem primitive_bounds (hp : p.Admissible) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ primitive p t ∧ primitive p t ≤ t := by
  have hi : IntervalIntegrable (profile p) volume 0 t := (profile_mono hp).intervalIntegrable ..
  refine ⟨intervalIntegral.integral_nonneg ht (fun x _ => (hp.βr0_pos _ (le_max_right x 0)).le), ?_⟩
  simpa [primitive] using intervalIntegral.integral_mono_on ht hi
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => hp.βr0_le_one _ (le_max_right x 0))

private noncomputable def hazard (p : Params) (q t : ℝ) := p.u * t + q * primitive p t

private noncomputable def kernel (p : Params) (q t : ℝ) := exp (-hazard p q t)

private theorem kernel_cont (hp : p.Admissible) (q : ℝ) : Continuous (kernel p q) := by
  unfold kernel hazard
  have h := primitive_cont hp
  fun_prop

private theorem profile_interval (hp : p.Admissible) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable p.βr0 volume 0 t := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le ht]
  exact hp.βr0_monotoneOn.mono Icc_subset_Ici_self

private theorem kernel_eq_survival (hp : p.Admissible) (q : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kernel p q t = exp (-∫ u in (0 : ℝ)..t, p.u + q * p.βr0 u) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const ((profile_interval hp ht).const_mul q),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    kernel, hazard, primitive_eq ht, mul_comm t p.u]

private theorem kernel_immune (hp : p.Admissible) (q c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    c * kernel p q T = c - ∫ t in (0 : ℝ)..T, (p.u + q * p.βr0 t) * (c * kernel p q t) := by
  have ha := intervalIntegrable_const (c := p.u) |>.add ((profile_interval hp hT).const_mul q)
  have h := congrArg (c * ·) (ProbabilityTheory.exp_neg_integral_eq_one_sub_integral ha)
  rw [← kernel_eq_survival hp q hT, mul_sub, mul_one, ← intervalIntegral.integral_const_mul] at h
  refine h.trans (congrArg (c - ·) (intervalIntegral.integral_congr fun t ht => ?_))
  rw [← kernel_eq_survival hp q ((uIcc_of_le hT ▸ ht).1)]
  ring

private theorem immune_unique (hp : p.Admissible) {q c : ℝ} {r : ℝ → ℝ}
    (hi : IntegrableOn (fun t => (p.u + q * p.βr0 t) * r t) (Ioi 0))
    (hsol : ∀ t, 0 ≤ t → r t = c - ∫ s in (0 : ℝ)..t, (p.u + q * p.βr0 s) * r s)
    {T : ℝ} (hT : 0 ≤ T) : r T = c * kernel p q T := by
  let a := fun t => p.u + q * p.βr0 t
  let k := fun t => (1 - c) * kernel p q t
  have ha {s : ℝ} (hs : 0 ≤ s) : IntervalIntegrable a volume 0 s :=
    intervalIntegrable_const.add ((profile_interval hp hs).const_mul q)
  have hr {s : ℝ} (hs : 0 ≤ s) : IntervalIntegrable (fun t => a t * r t) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hk {s : ℝ} (hs : 0 ≤ s) : IntervalIntegrable (fun t => a t * k t) volume 0 s :=
    (ha hs).mul_continuousOn (continuous_const.mul (kernel_cont hp q)).continuousOn
  -- The shifted solution starts at one even when the original influx is zero.
  have h := ProbabilityTheory.eq_exp_integral_of_eq_one_add_integral (a := fun t => -a t)
    (y := fun t => r t + k t) hT (ha hT).neg (by
      simp_rw [neg_mul]
      simpa only [mul_add, Pi.neg_def, Pi.add_def] using! ((hr hT).add (hk hT)).neg) (by
      intro s hs
      simp_rw [neg_mul]
      rw [intervalIntegral.integral_neg]
      simp only [mul_add, intervalIntegral.integral_add (hr hs.1) (hk hs.1)]
      linarith only [hsol s hs.1, kernel_immune hp q (1 - c) hs.1])
  rw [intervalIntegral.integral_neg] at h
  change r T + (1 - c) * kernel p q T = exp _ at h
  rw [kernel_eq_survival hp q hT] at h ⊢
  linear_combination h

-- Integrating the stationary equation over all ages gives the boundary influx.
private theorem immune_balance {r w : ℝ → ℝ} {c : ℝ} (hr : IntegrableOn r (Ioi 0))
    (hw : IntegrableOn w (Ioi 0)) (h : ∀ t, 0 ≤ t → r t = c - ∫ s in (0 : ℝ)..t, w s) :
    ∫ s in Ioi 0, w s = c := by
  have ht : Tendsto r atTop (𝓝 (c - ∫ s in Ioi 0, w s)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hw tendsto_id).const_sub c).congr'
      ((eventually_ge_atTop 0).mono fun t ht => (h t ht).symm)
  have hr' : IntegrableAtFilter r atTop volume := ⟨Ioi 0, Ioi_mem_atTop _, hr⟩
  have := hr'.eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hs
    exact top_unique ((volume_Ici (a := b)) ▸ measure_mono (show Ici b ⊆ s from hb))) ht
  linarith

local notation "ν" => volume.restrict (Ioi (0 : ℝ))

private theorem beta_meas (hp : p.Admissible) : AEStronglyMeasurable p.βr0 ν :=
  ((aemeasurable_restrict_of_monotoneOn measurableSet_Ici hp.βr0_monotoneOn).mono_set
    Ioi_subset_Ici_self).aestronglyMeasurable

private theorem kernel_bound (hp : p.Admissible) {q t : ℝ} (hq : -(p.u / 2) ≤ q) (ht : 0 ≤ t) :
    kernel p q t ≤ exp (-(p.u / 2) * t) := by
  obtain ⟨h₀, h₁⟩ := primitive_bounds hp ht
  apply exp_le_exp.mpr
  unfold hazard
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) h₀, mul_nonneg hp.u_pos.le (sub_nonneg.mpr h₁)]

private theorem kernel_int (hp : p.Admissible) {q : ℝ} (hq : -(p.u / 2) ≤ q) :
    IntegrableOn (kernel p q) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hp.u_pos)) 0).mono'
    (kernel_cont hp q).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < kernel p q t from exp_pos _)]
  exact kernel_bound hp hq ht.le

private theorem weighted_int (hp : p.Admissible) {q : ℝ} (hq : -(p.u / 2) ≤ q) :
    IntegrableOn (fun t => p.βr0 t * kernel p q t) (Ioi 0) := by
  apply Integrable.bdd_mul (c := 1) (kernel_int hp hq) (beta_meas hp)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
  simpa [Real.norm_eq_abs, abs_of_pos (hp.βr0_pos t ht.le)] using hp.βr0_le_one t ht.le

private noncomputable def weight (p : Params) (q : ℝ) := ∫ t in Ioi 0, p.βr0 t * kernel p q t

private noncomputable def moment (p : Params) (q : ℝ) :=
  ∫ t in Ioi 0, p.βr0 t * kernel p q t * primitive p t

private theorem weight_zero : weight p 0 = p.reinfectionIntegral := by
  simp [weight, kernel, hazard, Params.reinfectionIntegral, neg_mul]

private theorem moment_bound (hp : p.Admissible) {t q : ℝ} (ht : 0 < t) (hq : -(p.u / 2) ≤ q) :
    ‖p.βr0 t * kernel p q t * primitive p t‖ ≤ t * exp (-(p.u / 2) * t) := by
  have hk : 0 < kernel p q t := exp_pos _
  obtain ⟨h₀, h₁⟩ := primitive_bounds hp ht.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hp.βr0_pos t ht.le])]
  calc
    _ ≤ 1 * exp (-(p.u / 2) * t) * t := by
      gcongr
      · exact hp.βr0_le_one t ht.le
      · exact kernel_bound hp hq ht.le
    _ = _ := by ring

private theorem moment_dominating_int (hp : p.Admissible) :
    IntegrableOn (fun t => t * exp (-(p.u / 2) * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos
    (half_pos hp.u_pos)

private theorem weight_deriv (hp : p.Admissible) {q : ℝ} (hq : -(p.u / 2) < q) :
    HasDerivAt (weight p) (-moment p q) q := by
  let F := fun x t => p.βr0 t * kernel p x t
  let D := fun x t => -(F x t * primitive p t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F) (F' := D)
    (Ioi_mem_nhds hq)
    (.of_forall fun x => (beta_meas hp).mul (kernel_cont hp x).aestronglyMeasurable)
    (weighted_int hp hq.le)
    ((((beta_meas hp).mul (kernel_cont hp q).aestronglyMeasurable).mul
      (primitive_cont hp).aestronglyMeasurable).neg)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht x hx => by
      simpa [D, F] using moment_bound hp ht (le_of_lt hx))) (moment_dominating_int hp)
    (.of_forall fun t x _ => by
      dsimp [F, D, kernel, hazard]
      have hz := (((hasDerivAt_id x).mul_const (primitive p t)).const_add (p.u * t)).neg
      convert! hz.exp.const_mul (p.βr0 t) using 1
      simp
      ring)
  unfold weight moment
  simpa only [D, F, integral_neg] using h.2

private theorem weight_strict (hp : p.Admissible) :
    HasStrictDerivAt (weight p) (-moment p 0) 0 := by
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun q => -moment p q)
  · filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr (half_pos hp.u_pos))] with x hx
    exact weight_deriv hp hx
  apply ContinuousAt.neg
  apply continuousAt_of_dominated (bound := fun t => t * exp (-(p.u / 2) * t))
  · exact .of_forall fun q => ((beta_meas hp).mul (kernel_cont hp q).aestronglyMeasurable).mul
      (primitive_cont hp).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr (half_pos hp.u_pos))] with q hq
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => moment_bound hp ht (le_of_lt hq)
  · exact moment_dominating_int hp
  · exact .of_forall fun t => by unfold kernel hazard; fun_prop

-- Compartment ratios and the population balance, with the latent coordinate as parameter.
private noncomputable def aRatio (p : Params) := (1 - p.ρ) * p.σ / (p.γA + p.u)
private noncomputable def iRatio (p : Params) := p.ρ * p.σ / (p.γI + p.μ + p.u)
private noncomputable def recovery (p : Params) := p.γA * aRatio p + p.γI * iRatio p
private noncomputable def pop (p : Params) (s : ℝ) := (p.Λ - p.μ * iRatio p * s) / p.u
private noncomputable def frac (p : Params) (s : ℝ) := p.infectivity * s / pop p s
private noncomputable def loss (p : Params) (s : ℝ) := p.α + p.u + p.βs * frac p s
private noncomputable def susc (p : Params) (s : ℝ) := p.Λ / loss p s
private noncomputable def influx (p : Params) (s : ℝ) := p.α * susc p s + recovery p * s
private noncomputable def denom (p : Params) (s : ℝ) := p.α * p.Λ + recovery p * s * loss p s
private noncomputable def numSlope (p : Params) := (p.σ + p.u) *
  (p.βs - (p.α + p.u) * p.μ * iRatio p / (p.u * p.infectivity))
private noncomputable def demand (p : Params) (s : ℝ) :=
  (p.α * p.Λ * (p.criticalBeta * p.reinfectionIntegral) + numSlope p * s) / denom p s
private noncomputable def demandSlope (p : Params) :=
  (numSlope p - p.criticalBeta * p.reinfectionIntegral * recovery p * (p.α + p.u)) / (p.α * p.Λ)
private noncomputable def branchSlope (p : Params) :=
  (demandSlope p + p.criticalBeta ^ 2 * moment p 0 * (p.infectivity * p.u / p.Λ)) /
    p.reinfectionIntegral

private theorem threshold (hp : p.Admissible) :
    p.βs + p.α * p.criticalBeta * p.reinfectionIntegral =
      (p.σ + p.u) * (p.α + p.u) / (p.u * p.infectivity) := by
  rw [Params.criticalBeta]
  field_simp [hp.α_pos.ne', (Params.reinfectionIntegral_pos hp).ne']
  ring

private theorem frac_zero : frac p 0 = 0 := by simp [frac]
private theorem loss_zero : loss p 0 = p.α + p.u := by simp [loss, frac_zero]
private theorem denom_zero : denom p 0 = p.α * p.Λ := by simp [denom]
private theorem demand_zero (hp : p.Admissible) :
    demand p 0 = p.criticalBeta * p.reinfectionIntegral := by
  simp only [demand, mul_zero, add_zero, denom_zero]
  field_simp [hp.α_pos.ne', hp.Λ_pos.ne']

private theorem frac_deriv (hp : p.Admissible) :
    HasDerivAt (frac p) (p.infectivity * p.u / p.Λ) 0 := by
  have hn : pop p 0 ≠ 0 := by simp [pop, hp.u_pos.ne', hp.Λ_pos.ne']
  have h : HasDerivAt (pop p) (-(p.μ * iRatio p) / p.u) 0 := by
    unfold pop
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (p.μ * iRatio p)).const_sub p.Λ
    convert! h.div_const p.u using 1
    ring
  unfold frac
  convert! (((hasDerivAt_id (0 : ℝ)).const_mul p.infectivity).div h hn) using 1
  simp [pop]
  field_simp [hp.u_pos.ne', hp.Λ_pos.ne']

private theorem loss_deriv (hp : p.Admissible) :
    HasDerivAt (loss p) (p.βs * (p.infectivity * p.u / p.Λ)) 0 :=
  ((frac_deriv hp).const_mul p.βs).const_add _

private theorem denom_deriv (hp : p.Admissible) :
    HasDerivAt (denom p) (recovery p * (p.α + p.u)) 0 := by
  unfold denom
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (recovery p)).mul (loss_deriv hp)
  convert! h.const_add _ using 1
  simp [loss_zero]

private theorem demand_deriv (hp : p.Admissible) : HasDerivAt (demand p) (demandSlope p) 0 := by
  have hn : denom p 0 ≠ 0 := by rw [denom_zero]; positivity [hp.α_pos, hp.Λ_pos]
  unfold demand
  convert! (((hasDerivAt_id (0 : ℝ)).const_mul (numSlope p)).const_add _).div
    (denom_deriv hp) hn using 1
  simp [denom_zero, demandSlope]
  field_simp [hp.α_pos.ne', hp.Λ_pos.ne']

private theorem branch_slope_identity (hp : p.Admissible) :
    p.bifurcationCoefficient = -(2 * p.u / p.Λ * p.infectivity *
      (p.α * p.Λ / (p.α + p.u)) * p.reinfectionIntegral) * branchSlope p := by
  have hM : moment p 0 = ∫ t in Ioi 0, p.βr0 t * exp (-p.u * t) * ∫ h in (0 : ℝ)..t, p.βr0 h := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [kernel, hazard, primitive_eq (p := p) (le_of_lt ht), neg_mul]
  have hI := add_pos (add_pos hp.γI_pos hp.μ_pos) hp.u_pos
  have hK := Params.infectivity_pos hp
  have hJ := Params.reinfectionIntegral_pos hp
  have hcrit := threshold hp
  have hid : 1 + (1 - p.ρ) * p.σ / p.u + (p.γI + p.u) * p.ρ * p.σ / (p.u * (p.γI + p.μ + p.u)) =
      (p.σ + p.u - p.μ * iRatio p) / p.u := by
    unfold iRatio
    field_simp [hp.u_pos.ne', hI.ne']
    ring
  have hd : p.γA * (1 - p.ρ) * p.σ / (p.γA + p.u) +
      p.γI * p.ρ * p.σ / (p.γI + p.μ + p.u) = recovery p := by
    unfold recovery aRatio iRatio
    ring
  rw [Params.bifurcationCoefficient, hid, add_assoc, hd, ← hM, hcrit, branchSlope,
    demandSlope, numSlope]
  -- Eliminate the threshold relation without expanding either survival moment.
  have hb : p.α * p.criticalBeta * p.reinfectionIntegral =
      (p.σ + p.u) * (p.α + p.u) / (p.u * p.infectivity) - p.βs := by linarith
  field_simp [hp.Λ_pos.ne', hp.u_pos.ne', hp.αu_pos.ne', hp.α_pos.ne', hK.ne', hJ.ne'] at hb ⊢
  linear_combination (p.σ + p.u) * hb

-- Invert q ↦ q J(q) before dividing out the vanishing infectious fraction.
private theorem scalar_branch (hp : p.Admissible) :
    ∃ b q : ℝ → ℝ, b 0 = p.criticalBeta ∧ HasDerivAt b (branchSlope p) 0 ∧
      q 0 = 0 ∧ ContinuousAt q 0 ∧
      (∀ᶠ s in 𝓝 0, q s = b s * frac p s ∧ b s * weight p (q s) = demand p s) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0, p.criticalBeta),
        z.2 * weight p (z.2 * frac p z.1) = demand p z.1 → z.2 = b z.1 := by
  let f := fun t => t * weight p t
  have hf : HasStrictDerivAt f p.reinfectionIntegral 0 := by
    simpa [f, weight_zero, Pi.mul_def] using (hasStrictDerivAt_id (0 : ℝ)).mul (weight_strict hp)
  have hJ := (Params.reinfectionIntegral_pos hp).ne'
  let g := hf.localInverse f p.reinfectionIntegral 0 hJ
  have hl : ∀ᶠ t in 𝓝 0, g (f t) = t := hf.eventually_left_inverse hJ
  have hr : ∀ᶠ y in 𝓝 0, f (g y) = y := by simpa [f] using hf.eventually_right_inverse hJ
  have hg : HasDerivAt g p.reinfectionIntegral⁻¹ 0 := by
    simpa [f] using (hf.to_localInverse hJ).hasDerivAt
  have hg0 : g 0 = 0 := by simpa [f] using hl.self_of_nhds
  let y := fun s => frac p s * demand p s
  let q := fun s => g (y s)
  let b := fun s => demand p s / weight p (q s)
  have hy0 : y 0 = 0 := by simp [y, frac_zero]
  have hy : HasDerivAt y
      ((p.infectivity * p.u / p.Λ) * (p.criticalBeta * p.reinfectionIntegral)) 0 := by
    simpa [y, frac_zero, demand_zero hp, Pi.mul_def] using (frac_deriv hp).mul (demand_deriv hp)
  have hq : HasDerivAt q (p.criticalBeta * (p.infectivity * p.u / p.Λ)) 0 := by
    convert! (hg.comp_of_eq 0 hy hy0.symm) using 1
    field_simp
  have hq0 : q 0 = 0 := by simp [q, hy0, hg0]
  have hw := (weight_strict hp).hasDerivAt.comp_of_eq 0 hq hq0.symm
  have hw0 : weight p (q 0) = p.reinfectionIntegral := by rw [hq0, weight_zero]
  have hwne := hw0 ▸ hJ
  refine ⟨b, q, ?_, ?_, hq0, hq.continuousAt, ?_, ?_⟩
  · simp [b, demand_zero hp, hw0, hJ]
  · unfold b
    convert! (demand_deriv hp).div hw (show weight p (q 0) ≠ 0 by rwa [hw0]) using 1
    simp only [Function.comp_apply, hw0, demand_zero hp]
    unfold branchSlope
    field_simp
    ring
  · have hY : Tendsto y (𝓝 0) (𝓝 0) := by simpa only [hy0] using hy.continuousAt.tendsto
    filter_upwards [hY.eventually hr, hw.continuousAt.eventually_ne hwne] with s hs hne
    change q s * weight p (q s) = frac p s * demand p s at hs
    change weight p (q s) ≠ 0 at hne
    dsimp [b]
    exact ⟨by field_simp; linarith, div_mul_cancel₀ _ hne⟩
  · have hfst : Tendsto Prod.fst (𝓝 ((0 : ℝ), p.criticalBeta)) (𝓝 0) := continuousAt_fst
    have ht : Tendsto (fun z : ℝ × ℝ => z.2 * frac p z.1) (𝓝 (0, p.criticalBeta)) (𝓝 0) := by
      have hβ := (continuousAt_snd (p := ((0 : ℝ), p.criticalBeta))).tendsto
      simpa only [Function.comp_apply, frac_zero, mul_zero] using
        hβ.mul ((frac_deriv hp).continuousAt.tendsto.comp hfst)
    filter_upwards [ht.eventually hl, hfst.eventually (hw.continuousAt.eventually_ne hwne)]
      with z hz hne he
    have heq : y z.1 = f (z.2 * frac p z.1) := by dsimp [y, f]; rw [← he]; ring
    have hqz : q z.1 = z.2 * frac p z.1 := by change g (y _) = _; rwa [heq]
    change z.2 = demand p z.1 / weight p (q z.1)
    apply (eq_div_iff (show weight p (q z.1) ≠ 0 from hne)).2
    rwa [hqz]

-- Clearing the nonzero stationary denominators recovers the latent equation.
private theorem demand_iff (hp : p.Admissible) {s w : ℝ} (hn : pop p s ≠ 0)
    (hl : loss p s ≠ 0) (hd : denom p s ≠ 0) :
    w = demand p s ↔
      (p.βs * susc p s + w * influx p s) * p.infectivity = (p.σ + p.u) * pop p s := by
  have hK := (Params.infectivity_pos hp).ne'
  have hs : susc p s * loss p s = p.Λ := div_mul_cancel₀ _ hl
  have hc : denom p s = influx p s * loss p s := by
    unfold denom influx
    linear_combination -p.α * hs
  have hx : loss p s * pop p s = (p.α + p.u) * pop p s + p.βs * (p.infectivity * s) := by
    unfold loss frac
    field_simp
  have hb : p.α * p.criticalBeta * p.reinfectionIntegral =
      (p.σ + p.u) * (p.α + p.u) / (p.u * p.infectivity) - p.βs := by linarith [threshold hp]
  have hnum : p.α * p.Λ * (p.criticalBeta * p.reinfectionIntegral) + numSlope p * s =
      (p.σ + p.u) * (loss p s * pop p s) / p.infectivity - p.βs * p.Λ := by
    rw [show p.α * p.Λ * (p.criticalBeta * p.reinfectionIntegral) =
      p.Λ * (p.α * p.criticalBeta * p.reinfectionIntegral) by ring, hb, hx]
    unfold pop numSlope
    field_simp [hp.u_pos.ne']
    ring
  rw [demand, eq_div_iff hd, hc, hnum, eq_sub_iff_add_eq, eq_div_iff hK, ← hs]
  conv_rhs => rw [← mul_left_inj' hl]
  constructor <;> intro h <;> linear_combination h

private theorem ratio_balances (hp : p.Admissible) :
    (p.γA + p.u) * aRatio p = (1 - p.ρ) * p.σ ∧
    (p.γI + p.μ + p.u) * iRatio p = p.ρ * p.σ := by
  have hA := (add_pos hp.γA_pos hp.u_pos).ne'
  have hI := (add_pos (add_pos hp.γI_pos hp.μ_pos) hp.u_pos).ne'
  constructor <;> dsimp [aRatio, iRatio] <;> field_simp

private theorem infectivity_eq : p.infectivity = p.θ + p.ε * aRatio p + iRatio p := by
  unfold Params.infectivity aRatio iRatio
  ring

private noncomputable def weightedMass (p : Params) (r : ℝ → ℝ) := ∫ t in Ioi 0, p.βr0 t * r t

private theorem scaled_mass (v : ℝ) (r : ℝ → ℝ) :
    (∫ t in Ioi 0, v * p.βr0 t * r t) = v * weightedMass p r := by
  simp only [weightedMass, mul_assoc, integral_const_mul]

private theorem immune_integrable {q : ℝ} {r : ℝ → ℝ} (hr : IntegrableOn r (Ioi 0))
    (hw : IntegrableOn (fun t => p.βr0 t * r t) (Ioi 0)) :
    IntegrableOn (fun t => (p.u + q * p.βr0 t) * r t) (Ioi 0) := by
  simpa only [add_mul, mul_assoc] using! (hr.const_mul p.u).add (hw.const_mul q)

private theorem mass_eq {q c : ℝ} {r : ℝ → ℝ} (hr : IntegrableOn r (Ioi 0))
    (hw : IntegrableOn (fun t => p.βr0 t * r t) (Ioi 0))
    (hsol : ∀ t, 0 ≤ t → r t = c - ∫ s in (0 : ℝ)..t, (p.u + q * p.βr0 s) * r s) :
    p.u * (∫ t in Ioi 0, r t) + q * weightedMass p r = c := by
  have h := immune_balance hr (immune_integrable hr hw) hsol
  simpa only [weightedMass, add_mul, mul_assoc, integral_add (hr.const_mul p.u) (hw.const_mul q),
    integral_const_mul] using h

private theorem population_balance {x : State} {v l : ℝ}
    (hS : p.Λ - p.βs * x.S * l - (p.α + p.u) * x.S = 0)
    (hE : (p.βs * x.S + v * weightedMass p x.r) * l - (p.σ + p.u) * x.E = 0)
    (hA : (1 - p.ρ) * p.σ * x.E - (p.γA + p.u) * x.A = 0)
    (hI : p.ρ * p.σ * x.E - (p.γI + p.μ + p.u) * x.I = 0)
    (hR : p.u * (∫ t in Ioi 0, x.r t) + (v * l) * weightedMass p x.r =
      p.α * x.S + p.γA * x.A + p.γI * x.I) :
    p.u * x.total = p.Λ - p.μ * x.I := by
  unfold State.total
  linear_combination hR - hS - hE - hA - hI

private noncomputable def branchState (p : Params) (s q : ℝ) : State :=
  ⟨susc p s, s, aRatio p * s, iRatio p * s, fun t => influx p s * kernel p q t⟩

private theorem weighted_eq {q c : ℝ} {r : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → r t = c * kernel p q t) : weightedMass p r = c * weight p q := by
  unfold weightedMass weight
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [h t (le_of_lt ht)]
  ring

private theorem scaled_weight_int (hp : p.Admissible) {q : ℝ} (hq : -(p.u / 2) ≤ q) (c : ℝ) :
    IntegrableOn (fun t => p.βr0 t * (c * kernel p q t)) (Ioi 0) := by
  simpa only [mul_left_comm c] using! (weighted_int hp hq).const_mul c

private theorem branch_equilibrium (hp : p.Admissible) {s v q : ℝ} (hn : pop p s ≠ 0)
    (hl : loss p s ≠ 0) (hd : denom p s ≠ 0) (hq : -(p.u / 2) ≤ q)
    (hqv : q = v * frac p s) (hw : v * weight p q = demand p s) :
    p.IsEquilibrium v (branchState p s q) := by
  let x := branchState p s q
  have hr : IntegrableOn x.r (Ioi 0) := (kernel_int hp hq).const_mul _
  have hw' : IntegrableOn (fun t => p.βr0 t * x.r t) (Ioi 0) := scaled_weight_int hp hq _
  have hc : influx p s = p.α * x.S + p.γA * x.A + p.γI * x.I := by
    dsimp [x, branchState, influx, recovery]; ring
  have hsol : ∀ t, 0 ≤ t → x.r t = influx p s - ∫ h in (0 : ℝ)..t, (p.u + q * p.βr0 h) * x.r h :=
    fun _ ht => kernel_immune hp _ _ ht
  have hR := mass_eq hr hw' hsol
  rw [hc, hqv] at hR
  have hS : p.Λ - p.βs * x.S * frac p s - (p.α + p.u) * x.S = 0 := by
    have h : x.S * loss p s = p.Λ := div_mul_cancel₀ _ hl
    unfold loss at h
    linear_combination -h
  obtain ⟨ha, hi⟩ := ratio_balances hp
  have hA : (1 - p.ρ) * p.σ * x.E - (p.γA + p.u) * x.A = 0 := by
    change _ * s - _ * (aRatio p * s) = 0
    linear_combination -s * ha
  have hI : p.ρ * p.σ * x.E - (p.γI + p.μ + p.u) * x.I = 0 := by
    change _ * s - _ * (iRatio p * s) = 0
    linear_combination -s * hi
  have hE : (p.βs * x.S + v * weightedMass p x.r) * frac p s - (p.σ + p.u) * x.E = 0 := by
    rw [weighted_eq (r := x.r) (p := p) (q := q) (c := influx p s) (fun _ _ => rfl), frac]
    change (p.βs * susc p s + v * (influx p s * weight p q)) * _ - _ * s = 0
    field_simp [hn]
    linear_combination s * ((demand_iff hp hn hl hd).mp hw)
  have hpop : x.total = pop p s := by
    rw [pop, eq_div_iff hp.u_pos.ne', mul_comm]
    rw [mul_assoc]
    exact population_balance hS hE hA hI hR
  have hfrac : p.infectiousFraction x = frac p s := by
    rw [Params.infectiousFraction, hpop, frac, infectivity_eq]
    change (_ * s + _ * (aRatio p * s) + iRatio p * s) / _ = _
    ring
  change p.IsEquilibrium v x
  refine ⟨hr, hw', by rwa [hfrac], by rwa [scaled_mass, hfrac], hA, hI, ?_⟩
  intro t ht
  rw [← hc, hfrac, hsol t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro h _
  rw [hqv]
  ring

private theorem equilibrium_demand (hp : p.Admissible) {v : ℝ} {x : State}
    (hx : p.IsEquilibrium v x) (he : x.E ≠ 0) (hn : pop p x.E ≠ 0)
    (hl : loss p x.E ≠ 0) (hd : denom p x.E ≠ 0) :
    v * weight p (v * frac p x.E) = demand p x.E := by
  let l := p.infectiousFraction x
  let c := p.α * x.S + p.γA * x.A + p.γI * x.I
  have hsol : ∀ t, 0 ≤ t → x.r t = c - ∫ h in (0 : ℝ)..t, (p.u + v * l * p.βr0 h) * x.r h := by
    intro t ht
    rw [hx.immune t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro h _
    dsimp [l]; ring
  have hR := mass_eq hx.integrableOn_r hx.integrableOn_mul_r hsol
  have hE := hx.latent
  rw [scaled_mass] at hE
  have hpop := population_balance hx.susceptible hE hx.asymptomatic hx.symptomatic hR
  obtain ⟨ha, hi⟩ := ratio_balances hp
  have hA : x.A = aRatio p * x.E := by
    apply (mul_right_inj' (add_pos hp.γA_pos hp.u_pos).ne').mp
    linear_combination -hx.asymptomatic - x.E * ha
  have hI : x.I = iRatio p * x.E := by
    apply (mul_right_inj' (add_pos (add_pos hp.γI_pos hp.μ_pos) hp.u_pos).ne').mp
    linear_combination -hx.symptomatic - x.E * hi
  have hn' : x.total = pop p x.E := by
    rw [pop, eq_div_iff hp.u_pos.ne', mul_comm, hpop, hI]; ring
  have hf : l = frac p x.E := by
    unfold l Params.infectiousFraction frac
    rw [hn', infectivity_eq, hI, hA]; ring
  have hS : x.S = susc p x.E := by
    rw [susc, eq_div_iff hl, loss, ← hf]
    linear_combination -hx.susceptible
  have hc : c = influx p x.E := by dsimp [c, influx, recovery]; rw [hA, hI, hS]; ring
  have hmass := weighted_eq (fun t ht => immune_unique hp (immune_integrable hx.integrableOn_r
    hx.integrableOn_mul_r) hsol (T := t) ht)
  change (p.βs * x.S + v * weightedMass p x.r) * l - (p.σ + p.u) * x.E = 0 at hE
  rw [hmass, hc, hf, hS] at hE
  apply (demand_iff hp hn hl hd).mpr
  apply (mul_left_inj' he).mp
  generalize weight p (v * frac p x.E) = w at hE ⊢
  unfold frac at hE
  field_simp [hn] at hE
  linear_combination hE

private theorem susc_cont (hp : p.Admissible) : ContinuousAt (susc p) 0 :=
  continuousAt_const.div (loss_deriv hp).continuousAt (by rw [loss_zero]; exact hp.αu_pos.ne')

private theorem influx_cont (hp : p.Admissible) : ContinuousAt (influx p) 0 := by
  have := susc_cont hp
  unfold influx
  fun_prop

private theorem regular (hp : p.Admissible) : ∀ᶠ s in 𝓝 0,
    0 < pop p s ∧ 0 < loss p s ∧ 0 < denom p s ∧ 0 < influx p s := by
  have hn : ContinuousAt (pop p) 0 := by unfold pop; fun_prop
  have hn0 : 0 < pop p 0 := by simpa [pop] using div_pos hp.Λ_pos hp.u_pos
  have hl0 : 0 < loss p 0 := loss_zero ▸ hp.αu_pos
  have hd0 : 0 < denom p 0 := denom_zero ▸ mul_pos hp.α_pos hp.Λ_pos
  have hc0 : 0 < influx p 0 := by
    simpa [influx, susc, loss_zero] using mul_pos hp.α_pos (div_pos hp.Λ_pos hp.αu_pos)
  exact (hn.eventually (lt_mem_nhds hn0)).and (((loss_deriv hp).continuousAt.eventually
    (lt_mem_nhds hl0)).and (((denom_deriv hp).continuousAt.eventually (lt_mem_nhds hd0)).and
      ((influx_cont hp).eventually (lt_mem_nhds hc0))))

private theorem state_nonneg (hp : p.Admissible) {q s : ℝ} (hs : 0 ≤ s) (hl : 0 < loss p s)
    (hc : 0 < influx p s) : (branchState p s q).Nonneg := by
  have ha : 0 ≤ aRatio p := div_nonneg (mul_nonneg (sub_nonneg.mpr hp.ρ_le_one) hp.σ_pos.le)
    (add_pos hp.γA_pos hp.u_pos).le
  have hi : 0 < iRatio p := div_pos (mul_pos hp.ρ_pos hp.σ_pos)
    (add_pos (add_pos hp.γI_pos hp.μ_pos) hp.u_pos)
  exact ⟨(div_pos hp.Λ_pos hl).le, hs, mul_nonneg ha hs, mul_nonneg hi.le hs,
    fun t _ => (mul_pos hc (exp_pos _)).le⟩

private theorem density_zero (t : ℝ) :
    influx p 0 * kernel p 0 t = p.diseaseFreeEquilibrium.r t := by
  simp [influx, kernel, hazard, susc, loss_zero, Params.diseaseFreeEquilibrium, neg_mul,
    mul_div_assoc]

private theorem density_limit (hp : p.Admissible) {q : ℝ → ℝ} (hq : Tendsto q (𝓝 0) (𝓝 0)) :
    Tendsto (fun s => ∫ t in Ioi 0, |influx p s * kernel p (q s) t - p.diseaseFreeEquilibrium.r t|)
      (𝓝 0) (𝓝 0) := by
  let F := fun s t => |influx p s * kernel p (q s) t - influx p 0 * kernel p 0 t|
  let C := |influx p 0| + 1
  let bound := fun t => (C + |influx p 0|) * exp (-(p.u / 2) * t)
  have hsmall := hq.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hp.u_pos)))
  have hc : ∀ᶠ s in 𝓝 0, |influx p s| < C :=
    (influx_cont hp).abs.eventually (gt_mem_nhds (lt_add_one _))
  have hlim : Tendsto (fun s => ∫ t in Ioi 0, F s t) (𝓝 0) (𝓝 (∫ _ : ℝ in Ioi 0, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · refine .of_forall fun s => Continuous.aestronglyMeasurable ?_
      have := kernel_cont hp (q s)
      have := kernel_cont hp 0
      unfold F
      fun_prop
    · filter_upwards [hc, hsmall] with s hs hq'
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
      have h₁ : 0 < kernel p (q s) t := exp_pos _
      have h₂ : 0 < kernel p 0 t := exp_pos _
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_abs]
      calc
        _ ≤ |influx p s * kernel p (q s) t| + |influx p 0 * kernel p 0 t| := abs_sub _ _
        _ ≤ C * exp (-(p.u / 2) * t) + |influx p 0| * exp (-(p.u / 2) * t) := by
          rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos h₂]
          gcongr
          · exact kernel_bound hp (le_of_lt hq') ht.le
          · exact kernel_bound hp (neg_nonpos.mpr (half_pos hp.u_pos).le) ht.le
        _ = _ := by dsimp [bound]; ring
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hp.u_pos)) 0).const_mul _
    · refine .of_forall fun t => ?_
      have hk : ContinuousAt (fun z => kernel p z t) 0 := by unfold kernel hazard; fun_prop
      simpa [F] using (((influx_cont hp).tendsto.mul (hk.tendsto.comp hq)).sub_const
        (influx p 0 * kernel p 0 t)).abs
  simpa only [F, density_zero, integral_zero] using hlim

private theorem state_limit (hp : p.Admissible) {q : ℝ → ℝ} (hq : Tendsto q (𝓝 0) (𝓝 0)) :
    Tendsto (fun s => (branchState p s (q s)).l1Dist p.diseaseFreeEquilibrium) (𝓝 0) (𝓝 0) := by
  have hS : Tendsto (fun s => |susc p s - p.diseaseFreeEquilibrium.S|) (𝓝 0) (𝓝 0) := by
    simpa [susc, loss_zero, Params.diseaseFreeEquilibrium] using
      ((susc_cont hp).tendsto.sub_const (susc p 0)).abs
  have he : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).abs
  have ha := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (aRatio p)).abs
  have hi := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (iRatio p)).abs
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((((hS.add he).add ha).add hi).add (density_limit hp hq))
  simp only [mul_zero, abs_zero, add_zero, ENNReal.ofReal_zero] at hh
  apply hh.congr'
  filter_upwards [hq.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hp.u_pos)))] with s hs
  rw [State.l1Dist_eq_ofReal (x := branchState p s (q s))
    ((kernel_int hp (le_of_lt hs)).const_mul (influx p s))
    (Params.integrableOn_diseaseFreeEquilibrium_r hp.u_pos)]
  simp [branchState, Params.diseaseFreeEquilibrium]

private theorem branch_bifurcation (hp : p.Admissible) (hβ : 0 < p.criticalBeta)
    (hm : branchSlope p ≠ 0) : p.HasTranscriticalBifurcation (branchSlope p) := by
  obtain ⟨b, q, hb, hb', hq, hc, hbranch, huniq⟩ := scalar_branch hp
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [hq] using hc.tendsto
  have hlocal := (regular hp).and (hbranch.and (ht.eventually
    (lt_mem_nhds (neg_lt_zero.mpr (half_pos hp.u_pos)))))
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hlocal
  obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp huniq
  -- Keep the parameter neighborhood inside the positive scales of the model.
  let δ := min (min d e) p.criticalBeta
  have hδ : 0 < δ := lt_min (lt_min hd he) hβ
  have hδd : δ ≤ d := (min_le_left ..).trans (min_le_left ..)
  have hδe : δ ≤ e := (min_le_left ..).trans (min_le_right ..)
  have hball {s : ℝ} (hs : |s| < δ) : s ∈ Metric.ball (0 : ℝ) d := by
    simpa [Metric.mem_ball, Real.dist_eq] using hs.trans_le hδd
  refine ⟨hm, δ, hδ, b, fun s => branchState p s (q s), hb, hb', ?_, ?_,
    (state_limit hp ht).mono_left nhdsWithin_le_nhds, ?_⟩
  · intro s hs _
    obtain ⟨⟨hn, hl, hd', _⟩, ⟨hq', hw⟩, hbound⟩ := hds (hball (abs_lt.mpr hs))
    exact ⟨branch_equilibrium hp hn.ne' hl.ne' hd'.ne' hbound.le hq' hw, rfl⟩
  · intro s hs
    have h := hds (hball (s := s) (by rw [abs_of_pos hs.1]; exact hs.2))
    exact state_nonneg hp hs.1.le h.1.2.1 h.1.2.2.2
  · intro v x hv hx hstat hE
    have hs := (Params.abs_E_le_l1Dist_diseaseFreeEquilibrium (p := p) x).trans_lt hx
    rw [ENNReal.ofReal_lt_ofReal_iff hδ] at hs
    have hz : (x.E, v) ∈ Metric.ball ((0 : ℝ), p.criticalBeta) e := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using
        And.intro (hs.trans_le hδe) (hv.trans_le hδe)
    obtain ⟨⟨hn, hl, hd', _⟩, _⟩ := hds (hball hs)
    exact hes hz (equilibrium_demand hp hstat hE hn.ne' hl.ne' hd'.ne')

public section

/-- **Backward and forward bifurcation from waning immunity** (Jing, Xue and Yang 2024,
Theorem 1.1). Assume the source's standing hypotheses (`Params.Admissible`: positive rates,
`0 < ρ ≤ 1`, `θ, ε ∈ (0, 1]`, and a reinfection profile `β_{r0}` increasing on `[0, ∞)` with
values in `(0, 1]`) and a positive critical reinfection scale `β̄*` (`Params.criticalBeta`, at
which `R₀ = 1` by `Params.reproductionNumber_criticalBeta`). If the coefficient `a` of eq. (3),
with its misprint corrected (`Params.bifurcationCoefficient`), is positive, the disease-free
equilibrium undergoes at `β̄ = β̄*` a transcritical bifurcation
(`Params.HasTranscriticalBifurcation`) along a branch of negative slope: it is backward, so that
the endemic equilibria near the disease-free equilibrium have `R₀ < 1`
(`Params.HasTranscriticalBifurcation.backward`). If `a < 0`, it undergoes one along a branch of
positive slope: it is forward, so that those equilibria have `R₀ > 1`
(`Params.HasTranscriticalBifurcation.forward`).

Source: S. Jing, L. Xue and J. Yang, *Backward bifurcation arising from decline of immunity
against emerging infectious diseases*, Applied Mathematics Letters 158 (2024), 109241 (preprint
arXiv:2406.01957), Theorem 1.1, eq. (3) and §2. -/
theorem transcritical_bifurcation_criticalBeta (p : Params) (hp : p.Admissible)
    (hβ : 0 < p.criticalBeta) :
    (0 < p.bifurcationCoefficient → ∃ slope < 0, p.HasTranscriticalBifurcation slope) ∧
      (p.bifurcationCoefficient < 0 → ∃ slope > 0, p.HasTranscriticalBifurcation slope) := by
  have hsign : 0 < 2 * p.u / p.Λ * p.infectivity *
      (p.α * p.Λ / (p.α + p.u)) * p.reinfectionIntegral := by
    positivity [hp.u_pos, hp.Λ_pos, hp.α_pos, hp.αu_pos, Params.infectivity_pos hp,
      Params.reinfectionIntegral_pos hp]
  have h := branch_slope_identity hp
  constructor
  · intro ha
    have hm : branchSlope p < 0 := by
      rw [h, neg_mul, neg_pos] at ha
      exact neg_of_mul_neg_right ha hsign.le
    exact ⟨branchSlope p, hm, branch_bifurcation hp hβ hm.ne⟩
  · intro ha
    have hm : 0 < branchSlope p := by
      rw [h, neg_mul, neg_lt_zero] at ha
      exact pos_of_mul_pos_right ha hsign.le
    exact ⟨branchSlope p, hm, branch_bifurcation hp hβ hm.ne'⟩

end

end WantedExt.Biology.Epidemiology.ImmunityAgeReinfectionBifurcationWanted
