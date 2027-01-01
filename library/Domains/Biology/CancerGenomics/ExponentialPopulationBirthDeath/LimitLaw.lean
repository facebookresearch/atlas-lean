/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.LimitTransform
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic

/-!
# Limit law given survival

Integer arguments of the Laplace transform give all moments of the
exponential of minus the limit. Compact moment determinacy identifies
that distribution on the unit interval. Applying minus the logarithm
recovers the law of the limit.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a : ℝ} {u : PMF ℕ}

/-- Apply `ext_of_forall_integral_pow_eq_of_compl_Icc` after mapping both
nonnegative laws by `x ↦ exp (-x)`. -/
private lemma ext_laplace_nat {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (he : ∀ k : ℕ, ∫ x, exp (-(k * x)) ∂μ = ∫ x, exp (-(k * x)) ∂ν) : μ = ν := by
  let f (x : ℝ) := exp (-x)
  let g (x : ℝ) := -log x
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hgf : g ∘ f = id := by ext; simp [f, g]
  have hc (P : Measure ℝ) (h : ∀ᵐ x ∂P, 0 ≤ x) : P.map f (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hf measurableSet_Icc.compl]
    exact ae_iff.mp (h.mono fun x hx ↦ show f x ∈ Set.Icc 0 1 from
      ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩)
  have h : μ.map f = ν.map f := by
    refine ext_of_forall_integral_pow_eq_of_compl_Icc (hc _ hμ) (hc _ hν) fun k ↦ ?_
    rw [integral_map hf.aemeasurable (by fun_prop), integral_map hf.aemeasurable (by fun_prop)]
    simpa only [f, ← exp_nat_mul, mul_neg] using he k
  have hm := congrArg (Measure.map g) h
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at hm

/-- For positive lifetime rate and supercritical binary offspring, the
martingale limit conditional on survival has exponential law with rate
one minus the extinction probability. -/
public theorem conditional_law (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    HasLaw (martingaleLimit a u) (expMeasure (1 - (u 0).toReal / (u 2).toReal))
      (noiseLaw u)[|{ω | Survives a ω}] := by
  have hq := survival_pos hlt
  let := isProbabilityMeasure_expMeasure hq
  let P := (noiseLaw u)[|{ω | Survives a ω}]
  have hS : (noiseLaw u) {ω | Survives a ω} ≠ 0 := by
    apply mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    rw [survival_real ha hu hlt]
    exact hq.ne'
  let hP : IsProbabilityMeasure P := cond_isProbabilityMeasure hS
  have hm : AEMeasurable (martingaleLimit a u) P :=
    (aemeasurable_limit ha hu hlt).mono_ac cond_absolutelyContinuous
  let : IsProbabilityMeasure (P.map (martingaleLimit a u)) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr hP
  refine ⟨hm, ext_laplace_nat ?_ (ae_nonneg_gammaMeasure ..) fun k ↦ ?_⟩
  · rw [ae_map_iff hm (by measurability)]
    exact cond_absolutelyContinuous.ae_le ((population_limit ha hu hlt).mono fun _ h ↦ h.2.1)
  · rw [integral_map hm (by fun_prop), ← DriftDivisionThreshold.cycleLaplace,
      (DriftDivisionThreshold.extinctionThreshold_expMeasure hq).1 _ (Nat.cast_nonneg _)]
    exact conditional_transform ha hu hlt (Nat.cast_nonneg _)

/-- For a positive lifetime rate and supercritical binary offspring, almost
every surviving realization has a strictly positive martingale limit. -/
public theorem ae_positive_limit (ha : 0 < a) (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω → 0 < martingaleLimit a u ω := by
  have hq := survival_pos hlt
  let := isProbabilityMeasure_expMeasure hq
  have h : ∀ᵐ ω ∂(noiseLaw u)[|{ω | Survives a ω}], 0 < martingaleLimit a u ω := by
    refine ((conditional_law ha hu hlt).ae_iff (p := fun x ↦ 0 < x) (by measurability)).mpr ?_
    rw [ae_iff_prob_eq_one (by measurability), ← ofReal_measureReal]
    change ENNReal.ofReal ((expMeasure _).real (Set.Ioi 0)) = 1
    rw [expMeasure_real_Ioi_of_nonneg hq le_rfl, mul_zero, neg_zero, exp_zero, ENNReal.ofReal_one]
  apply (ae_restrict_iff' (measurableSet_survives a)).mp
  rw [ae_iff, ProbabilityTheory.cond, smul_apply, smul_eq_mul] at h
  exact ae_iff.mpr ((mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
