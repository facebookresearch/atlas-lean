/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Linear combinations of independent standard Gaussians

A linear combination `∑ₖ aₖ Zₖ` of independent standard normal variables `Zₖ` has the normal law
with mean `0` and variance `∑ₖ aₖ²`, that is `∑ₖ aₖ Zₖ = ‖a‖ Z` in law for a standard normal `Z`
(the additivity formula of Harrington, Ho and Meshkat, *A parameter-free model comparison test using
differential algebra*, Complexity 2019, Section 4.1, equation (4.1) of the preprint
arXiv:1603.09730v1). The proof is an induction on the finset of summands from
`ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun`.
-/

@[expose] public section

namespace MathlibExt.Probability.Distributions.GaussianLinearCombination

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- **A finite linear combination of independent standard Gaussians is Gaussian**: for
independent standard normal `Zₖ` and real coefficients `aₖ`, `∑ₖ∈s aₖ Zₖ` has the law
`N(0, ∑ₖ∈s aₖ²)`. -/
theorem hasLaw_finsetSum_mul_gaussianReal (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (a : ι → ℝ) (s : Finset ι) :
    HasLaw (fun ω => ∑ k ∈ s, a k * Z k ω) (gaussianReal 0 (∑ k ∈ s, a k ^ 2).toNNReal) P := by
  classical
  have hterm : ∀ k, HasLaw (fun ω => a k * Z k ω) (gaussianReal 0 (a k ^ 2).toNNReal) P := by
    intro k
    have h := gaussianReal_const_mul (hlaw k) (a k)
    rwa [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg (a k))] at h
  have hind : iIndepFun (fun k ω => a k * Z k ω) P :=
    hindep.comp (fun k x => a k * x) (fun k => by fun_prop)
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [Measure.map_const]
  | insert j s hj ih =>
    have hind' : IndepFun (fun ω => a j * Z j ω) (fun ω => ∑ k ∈ s, a k * Z k ω) P := by
      have h := (hind.indepFun_finsetSum_of_notMem₀ (fun k => (hterm k).aemeasurable) hj).symm
      rwa [Finset.sum_fn] at h
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind' (hterm j) ih
    simp only [Finset.sum_insert hj]
    rw [Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _), ← add_zero 0]
    exact ⟨(hterm j).aemeasurable.fun_add ih.aemeasurable, hsum⟩

/-- **The additivity formula for independent standard Gaussians**: `∑ₖ aₖ Zₖ` has the normal law
with mean `0` and variance `∑ₖ aₖ²`, that is `∑ₖ aₖ Zₖ = ‖a‖ Z` in law for a standard normal `Z`. -/
theorem hasLaw_sum_mul_gaussianReal [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (a : ι → ℝ) :
    HasLaw (fun ω => ∑ k, a k * Z k ω) (gaussianReal 0 (∑ k, a k ^ 2).toNNReal) P :=
  hasLaw_finsetSum_mul_gaussianReal P Z hlaw hindep a Finset.univ

end MathlibExt.Probability.Distributions.GaussianLinearCombination
