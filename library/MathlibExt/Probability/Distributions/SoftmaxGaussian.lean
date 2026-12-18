/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Softmax of Gaussian coordinates

`softmaxLaw` sends any law of finitely many real scores to a law supported on the open
simplex. In particular, `softmaxLaw (iidGaussianScores ι)` uses independent `N(0,1)` logits,
one per component. This differs from taking independent `N(0,1)` additive log-ratios:
against a fixed reference `r`, the log-ratios are the differences `X i - X r`.
-/

@[expose] public noncomputable section

namespace ProbabilityTheory

open MeasureTheory

/-- The joint probability law of independent standard normal real scores on a finite index set. -/
def iidGaussianScores (ι : Type*) [Fintype ι] : ProbabilityMeasure (ι → ℝ) :=
  ⟨Measure.pi (fun _ => gaussianReal 0 1), by infer_instance⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The softmax pushforward of a probability law on a nonempty finite vector of real scores.
For Gaussian scores this is a logistic-normal law; the input coordinates need not be independent. -/
def softmaxLaw (P : ProbabilityMeasure (ι → ℝ)) : ProbabilityMeasure (ι → ℝ) :=
  P.map (fun x i => (Real.softmaxDist x).weights i)

private lemma coe_softmaxLaw (P : ProbabilityMeasure (ι → ℝ)) :
    (softmaxLaw P : Measure (ι → ℝ)) = (P : Measure (ι → ℝ)).map Real.softmax := by
  change (P : Measure (ι → ℝ)).map (fun x i => (Real.softmaxDist x).weights i) = _
  simp only [Real.softmaxDist_weights]

/-- Under the softmax image of any real score law on a nonempty finite index set, all
coordinates are strictly positive and their sum is one, almost surely. -/
theorem softmaxLaw_simplex (P : ProbabilityMeasure (ι → ℝ)) :
    ∀ᵐ z ∂(softmaxLaw P : Measure (ι → ℝ)), (∀ i, 0 < z i) ∧ ∑ i, z i = 1 := by
  rw [coe_softmaxLaw]
  refine Filter.Eventually.and ?_ ?_
  · rw [ae_all_iff]
    intro i
    rw [ae_map_iff (by unfold Real.softmax; fun_prop)
      (measurableSet_lt measurable_const (measurable_pi_apply i))]
    exact ae_of_all _ fun z => Real.softmax_pos z i
  · rw [ae_map_iff (by unfold Real.softmax; fun_prop)
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact ae_of_all _ Real.sum_softmax

private lemma softmax_contrast (x : ι → ℝ) (i r : ι) :
    Real.log (Real.softmax x i / Real.softmax x r) = x i - x r := by
  rw [Real.log_div (Real.softmax_pos _ _).ne' (Real.softmax_pos _ _).ne',
    Real.log_softmax, Real.log_softmax]
  ring

/-- For any probability law on finitely many real scores and any two indices, the log-ratio
of their softmax proportions has the law of the corresponding score difference. -/
theorem map_logRatio_softmaxLaw (P : ProbabilityMeasure (ι → ℝ)) (i r : ι) :
    (softmaxLaw P : Measure (ι → ℝ)).map (fun z => Real.log (z i / z r)) =
      (P : Measure (ι → ℝ)).map (fun x => x i - x r) := by
  rw [coe_softmaxLaw, Measure.map_map (by fun_prop) (by unfold Real.softmax; fun_prop)]
  congr 1
  exact funext (fun x => softmax_contrast x i r)

/-- For independent standard normal scores, the additive log-ratio of two *distinct*
softmax coordinates is centered normal with variance two, not one. -/
theorem map_logRatio_iidGaussianScores {i r : ι} (hir : i ≠ r) :
    (softmaxLaw (iidGaussianScores ι) : Measure (ι → ℝ)).map (fun z => Real.log (z i / z r)) =
      gaussianReal 0 2 := by
  rw [map_logRatio_softmaxLaw]
  let μ := fun _ : ι => gaussianReal 0 1
  have h (j : ι) : HasLaw (Function.eval j) (gaussianReal 0 1) (Measure.pi μ) :=
    (measurePreserving_eval μ j).hasLaw
  have hind := (iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hir
  have hdiff := gaussianReal_add_gaussianReal_of_indepFun hind.neg_right (h i)
    (gaussianReal_neg (h r))
  change (Measure.pi μ).map (fun x => x i - x r) = _
  simpa only [sub_eq_add_neg, Pi.add_def, Pi.neg_def, Function.eval, id_eq, neg_zero,
    add_zero, one_add_one_eq_two] using hdiff

/-- For the softmax of independent standard normal scores, log-ratios with a common reference
`r` have covariance one when `i, j, r` are pairwise distinct. Together with the variance two
of each non-reference log-ratio, this gives the additive-log-ratio covariance `I + 11ᵀ`. -/
theorem covariance_logRatio_iidGaussianScores {i j r : ι} (hij : i ≠ j) (hir : i ≠ r)
    (hjr : j ≠ r) : cov[fun z => Real.log (z i / z r), fun z => Real.log (z j / z r);
      (softmaxLaw (iidGaussianScores ι) : Measure (ι → ℝ))] = 1 := by
  let μ := fun _ : ι => gaussianReal 0 1
  have hp (d : ι) := measurePreserving_eval μ d
  have hm (d : ι) : MemLp (Function.eval d) 2 (Measure.pi μ) :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hp d)
  have hz {a b : ι} (hab : a ≠ b) :
      cov[Function.eval a, Function.eval b; Measure.pi μ] = 0 := by
    have hab' := (iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hab
    exact hab'.covariance_eq_zero (hm a) (hm b)
  have hlog (d : ι) : Measurable (fun z : ι → ℝ => Real.log (z d / z r)) := by fun_prop
  rw [coe_softmaxLaw, covariance_map_fun (hlog i).aestronglyMeasurable
    (hlog j).aestronglyMeasurable (by unfold Real.softmax; fun_prop)]
  simp only [softmax_contrast]
  change cov[fun x => x i - x r, fun x => x j - x r; Measure.pi μ] = _
  rw [covariance_fun_sub_fun_sub (hm i) (hm r) (hm j) (hm r), hz hij, hz hir, hz hjr.symm,
    covariance_self (hm r).aemeasurable]
  have hvar := (hp r).variance_fun_comp (f := id) aemeasurable_id
  simpa [μ, variance_id_gaussianReal] using hvar

end ProbabilityTheory
