/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.KacBernstein
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Tests for independence of sums and differences -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.KacBernstein
open scoped ProbabilityTheory NNReal
namespace MathlibExtTest.Probability.KacBernstein

-- Different means impose no obstruction. Taking v = 0 includes distinct constants.
example (a b : ℝ) (v : ℝ≥0) : IndepFun (Prod.fst + Prod.snd) (Prod.fst - Prod.snd)
    ((gaussianReal a v).prod (gaussianReal b v)) := by
  let P := (gaussianReal a v).prod (gaussianReal b v)
  have hx : HasLaw Prod.fst (gaussianReal a v) P := measurePreserving_fst.hasLaw
  have hy : HasLaw Prod.snd (gaussianReal b v) P := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  exact (indep_sum_sub_iff measurable_fst measurable_snd hi).2
    ⟨hx.hasGaussianLaw, hy.hasGaussianLaw, by rw [hx.variance_eq, hy.variance_eq]; simp⟩

private abbrev coin := bernoulliMeasure (0 : ℝ) 1 ⟨1 / 2, by constructor <;> norm_num⟩

-- Equal variance and even identical laws do not suffice. The fair coin transform vanishes.
example : ¬ IndepFun (Prod.fst + Prod.snd) (Prod.fst - Prod.snd) (coin.prod coin) := by
  intro h
  have hi : IndepFun Prod.fst Prod.snd (coin.prod coin) := indepFun_prod measurable_id measurable_id
  have gx := ((indep_sum_sub_iff measurable_fst measurable_snd hi).1 h).1
  have law := gx.map_eq_gaussianReal
  rw [(measurePreserving_fst (μ := coin) (ν := coin)).map_eq] at law
  have zero : charFun coin Real.pi = 0 := by
    rw [charFun_apply_real, integral_bernoulliMeasure]
    norm_num [Complex.real_smul, Complex.exp_pi_mul_I]
  rw [law, charFun_gaussianReal] at zero; exact Complex.exp_ne_zero _ zero

private abbrev N := gaussianReal 0 1
private abbrev line (s : ℝ) := (ContinuousLinearMap.id ℝ ℝ).prod (s • ContinuousLinearMap.id ℝ ℝ)
private abbrev G (s : ℝ) := N.map (line s)
private abbrev L := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev M := ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma entry (s : ℝ) : covarianceBilinDual (G s) L M = s := by
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  change cov[id, fun x : ℝ ↦ s * x; N] = s
  rw [covariance_const_mul_right]; change s * cov[id, id; gaussianReal 0 1] = s
  rw [covariance_self aemeasurable_id, variance_id_gaussianReal]; simp

-- Both planar laws are singular and have the same coordinate variances. The sign of the
-- off-diagonal covariance distinguishes them, and rules out independent sum and difference.
example : Var[Prod.fst; G 1] = Var[Prod.fst; G (-1)] ∧
    Var[Prod.snd; G 1] = Var[Prod.snd; G (-1)] ∧
    ¬ IndepFun (Prod.fst + Prod.snd) (Prod.fst - Prod.snd) ((G 1).prod (G (-1))) := by
  have var₁ (s : ℝ) : Var[Prod.fst; G s] = 1 := by
    rw [variance_map (by fun_prop) (by fun_prop)]; exact variance_id_gaussianReal
  have var₂ (s : ℝ) : Var[Prod.snd; G s] = s ^ 2 := by
    rw [variance_map (by fun_prop) (by fun_prop)]
    change Var[fun x : ℝ ↦ s * x; N] = s ^ 2
    rw [variance_const_mul]; change s ^ 2 * Var[id; gaussianReal 0 1] = s ^ 2
    rw [variance_id_gaussianReal]; simp
  refine ⟨by rw [var₁, var₁], by rw [var₂, var₂]; norm_num, fun h ↦ ?_⟩
  let P := (G 1).prod (G (-1))
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have e := ((indep_sum_sub_iff_covarianceBilinDual measurable_fst measurable_snd hi).1 h).2.2
  rw [(measurePreserving_fst (μ := G 1) (ν := G (-1))).map_eq,
    (measurePreserving_snd (μ := G 1) (ν := G (-1))).map_eq] at e
  have bad := congrArg (fun B : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) →L[ℝ] ℝ ↦ B L M) e
  change covarianceBilinDual (G 1) L M = covarianceBilinDual (G (-1)) L M at bad
  rw [entry, entry] at bad; norm_num at bad

-- Matched singular covariances are sufficient; no joint density is needed.
example (s : ℝ) : IndepFun (Prod.fst + Prod.snd) (Prod.fst - Prod.snd) ((G s).prod (G s)) := by
  let P := (G s).prod (G s)
  have hx : HasLaw Prod.fst (G s) P := measurePreserving_fst.hasLaw
  have hy : HasLaw Prod.snd (G s) P := measurePreserving_snd.hasLaw
  have hi : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  exact (indep_sum_sub_iff_covarianceBilinDual measurable_fst measurable_snd hi).2
    ⟨hx.hasGaussianLaw, hy.hasGaussianLaw, by rw [hx.map_eq, hy.map_eq]⟩

end MathlibExtTest.Probability.KacBernstein
