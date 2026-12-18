/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PointNormalPosteriorMean

/-!
# Tests for the posterior mean marker effect under a point-normal prior

A non-vacuity witness for `posteriorMean_eq_pointNormal`: one marker (`M = 1`) with SNP
heritability `h² = 1/2`, causal fraction `p = 1/2` and `N = 4` training individuals, on the
sample space `(Bool × ℝ) × ℝ` with the law `pointNormalPrior 1 (1/2) (1/2) ⊗ N(0, 1/4)`. The
prior's slab is `N(0, 1)`, so the marker's effect has second moment `1/2 = h² / M`, as the
`PRSModel` requires, and the model satisfies every hypothesis of the theorem. The theorem then
gives `E[β | β̃] = (4/5) P(c | β̃) β̃` almost surely for this witness, with the shrinkage factor
`(1 + M p / (N h²))⁻¹ = 4/5`.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open WantedExt.Biology.PointNormalPosteriorMeanWanted

namespace DomainsTest.Biology.StatisticalGenetics.PointNormalPosteriorMean

-- The witness prior: causal with probability `1/2`, then with effect `N(0, 1)`.
private noncomputable abbrev prior : Measure (Bool × ℝ) := pointNormalPrior 1 (1 / 2) (1 / 2)

-- The witness noise `N(0, 1/4)`, the sampling variance `1 / N` for `N = 4`.
private noncomputable abbrev noise : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (1 / ((4 : ℕ) : ℝ)))

-- The witness law of `((c, β), e)`.
private noncomputable abbrev law : Measure ((Bool × ℝ) × ℝ) := prior.prod noise

private theorem prior_eq : prior = ENNReal.ofReal (1 / 2) •
    (gaussianReal 0 1).map (fun b => (true, b)) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (false, (0 : ℝ)) := by
  have h : Real.toNNReal ((1 / 2 : ℝ) / (((1 : ℕ) : ℝ) * (1 / 2))) = 1 := by norm_num
  rw [prior, pointNormalPrior, h]
  norm_num

instance : IsProbabilityMeasure prior := by
  constructor
  rw [prior_eq]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop : Measurable fun b : ℝ => (true, b)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- `∫ x² dN(0, v) = v`.
private theorem integral_mul_self_gaussianReal (v : NNReal) :
    ∫ x, x * x ∂gaussianReal 0 v = v := by
  simpa [variance_eq_integral measurable_id'.aemeasurable, sq] using
    variance_fun_id_gaussianReal (μ := 0) (v := v)

private theorem memLp_effect_prior : MemLp (fun z : Bool × ℝ => z.2) 2 prior := by
  rw [prior_eq]
  refine (MemLp.smul_measure ?_ ENNReal.ofReal_ne_top).add_measure
    (MemLp.smul_measure ?_ ENNReal.ofReal_ne_top)
  · rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    exact memLp_id_gaussianReal 2
  · exact memLp_dirac (by simp)

private theorem integral_effect_sq_prior : ∫ z, z.2 * z.2 ∂prior = 1 / 2 := by
  have hint : Integrable (fun z : Bool × ℝ => z.2 * z.2) prior :=
    memLp_effect_prior.integrable_mul memLp_effect_prior
  rw [prior_eq] at hint ⊢
  rw [integral_add_measure (hint.mono_measure (Measure.le_add_right le_rfl))
      (hint.mono_measure (Measure.le_add_left le_rfl)),
    integral_smul_measure, integral_smul_measure,
    integral_map (by fun_prop) (by fun_prop), integral_dirac]
  simp only [integral_mul_self_gaussianReal]
  norm_num

/-- The witness model: one marker with effect `β = z.1.2` and error `e = z.2`, so that
`h² = 1/2` and `s² = 1/4`. -/
private noncomputable def witness : PRSModel law 1 where
  h2 := 1 / 2
  s2 := 1 / 4
  beta := fun _ ω => ω.1.2
  err := fun _ ω => ω.2
  memLp_beta := fun _ => memLp_effect_prior.comp_fst noise
  memLp_err := fun _ => (memLp_id_gaussianReal 2).comp_snd prior
  integral_beta_mul := by
    intro k l
    rw [ite_eq_left (Subsingleton.elim k l), integral_fun_fst (fun z : Bool × ℝ => z.2 * z.2),
      integral_effect_sq_prior, probReal_univ, one_smul]
    norm_num
  integral_err_mul := by
    intro k l
    rw [ite_eq_left (Subsingleton.elim k l), integral_fun_snd (fun x : ℝ => x * x),
      integral_mul_self_gaussianReal, probReal_univ, one_smul]
    norm_num
  integral_beta_mul_err := by
    intro k l
    rw [integral_prod_mul (fun z : Bool × ℝ => z.2) (fun x : ℝ => x), integral_id_gaussianReal,
      mul_zero]

private theorem hasLaw_prior :
    HasLaw (fun ω : (Bool × ℝ) × ℝ => (ω.1.1, ω.1.2)) prior law := by
  refine ⟨by fun_prop, ?_⟩
  change law.map Prod.fst = prior
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem hasLaw_noise : HasLaw (fun ω : (Bool × ℝ) × ℝ => ω.2) noise law := by
  refine ⟨by fun_prop, ?_⟩
  change law.map Prod.snd = noise
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private theorem measurable_triple :
    Measurable fun ω : (Bool × ℝ) × ℝ => (ω.1.1, ω.1.2, ω.2) := by
  fun_prop

-- The witness satisfies every hypothesis of `posteriorMean_eq_pointNormal`, and the posterior
-- mean is `(4/5) P(c | β̃) β̃`.
example : ∀ i : Fin 1,
    law[witness.beta i | MeasurableSpace.comap (witness.betaHat i) inferInstance] =ᵐ[law]
      fun ω => (4 / 5 : ℝ) * posteriorCausalProbability 1 4 (1 / 2) (1 / 2)
        (witness.betaHat i ω) * witness.betaHat i ω := by
  intro i
  have h := (posteriorMean_eq_pointNormal law 1 4 witness (1 / 2) (fun _ ω => ω.1.1) one_pos
    (by norm_num) ⟨by norm_num [witness], by norm_num [witness]⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num [witness]) (fun _ => measurable_triple) (fun _ => hasLaw_prior)
    (fun _ => hasLaw_noise)
    (fun _ => (indepFun_prod (μ := prior) (ν := noise) measurable_id measurable_id).symm)
    iIndepFun.of_subsingleton i).2.1
  refine h.trans (ae_of_all _ fun ω => ?_)
  simp only [witness]
  norm_num

-- At `p = 1` the posterior causal probability is one at every estimate.
example (b : ℝ) : posteriorCausalProbability 1 4 (1 / 2) 1 b = 1 := by
  have hs : 0 < gaussianPDFReal 0 (Real.toNNReal ((1 / 2 : ℝ) / (((1 : ℕ) : ℝ) * 1) +
      1 / ((4 : ℕ) : ℝ))) b := gaussianPDFReal_pos _ _ _ (by norm_num)
  unfold posteriorCausalProbability
  simp only [one_mul, sub_self, zero_mul, add_zero]
  exact div_self hs.ne'

end DomainsTest.Biology.StatisticalGenetics.PointNormalPosteriorMean
