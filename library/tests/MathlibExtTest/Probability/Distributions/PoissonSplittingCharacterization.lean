/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonSplittingCharacterization
import Mathlib.Tactic

/-! # Independent and dependent binomial splittings -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory unitInterval
namespace MathlibExtTest.Probability.PoissonSplittingCharacterization

private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev kept := (Prod.snd : ℕ × ℕ → ℕ)
private abbrev rest (z : ℕ × ℕ) := z.1 - z.2

-- The same concrete marking probability splits every Poisson rate, including zero.
example (r : ℝ≥0) : IndepFun kept rest (poissonMeasure r ⊗ₘ binomialKernel half) :=
  (indepFun_binomialKernel_sub_iff_poissonMeasure _ half (by norm_num [half])
    (by norm_num [half])).2 ⟨r, rfl⟩

-- The Bernoulli(1/2) total is not Poisson even though its mass at zero is positive.
private lemma notPoisson (r : ℝ≥0) : binomial 1 half ≠ poissonMeasure r := by
  intro he
  have h₁ := congrArg (fun μ : Measure ℕ ↦ μ.real {1}) he
  have h₂ := congrArg (fun μ : Measure ℕ ↦ μ.real {2}) he
  by_cases hr : r = 0
  · subst r; norm_num [binomial_real_singleton, poissonMeasure_real_singleton, half] at h₁
  · have hpos := poissonMeasure_real_singleton_pos 2 (pos_iff_ne_zero.2 hr)
    norm_num [binomial_real_singleton, half] at h₂
    linarith

example : ¬ IndepFun kept rest (binomial 1 half ⊗ₘ binomialKernel half) := by
  rw [indepFun_binomialKernel_sub_iff_poissonMeasure _ half
    (by norm_num [half]) (by norm_num [half])]
  exact fun ⟨r, hr⟩ ↦ notPoisson r hr

-- At retention zero the retained count, the second coordinate of the kernel pair, is constant
-- almost surely, even for the same non-Poisson input; the interior-probability restriction is
-- substantive.
example (ν : Measure ℕ) [IsProbabilityMeasure ν] : IndepFun kept rest (ν ⊗ₘ binomialKernel 0) := by
  apply (indepFun_const_left (μ := ν ⊗ₘ binomialKernel 0) (0 : ℕ) rest).congr
    _ Filter.EventuallyEq.rfl
  apply Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet
  apply ae_of_all; intro n
  apply (ae_iff_of_countable).2; intro k hk
  by_contra h
  have hzero : (binomial n 0) {k} = 0 := by
    have hne : k ≠ 0 := Ne.symm h
    simp [binomial_singleton, hne]
  exact hk hzero

-- Recover a named rate from just the two-slice identity and the first two total masses.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (ν ⊗ₘ binomialKernel half) P)
    (h₀ : ν.real {0} = Real.exp (-3)) (h₁ : ν.real {1} = 3 * Real.exp (-3))
    (hw : ∀ n : ℕ, P.real (X ⁻¹' {n} ∩ Y ⁻¹' {1}) * P.real (X ⁻¹' {0} ∩ Y ⁻¹' {0}) =
      P.real (X ⁻¹' {n} ∩ Y ⁻¹' {0}) * P.real (X ⁻¹' {0} ∩ Y ⁻¹' {1})) : ν = poissonMeasure 3 := by
  have he := poissonMeasure_of_split_slices h (by norm_num [half]) (by norm_num [half])
    (h₀ ▸ Real.exp_pos _) hw
  simpa [h₀, h₁, (Real.exp_pos (-3)).ne'] using he

end MathlibExtTest.Probability.PoissonSplittingCharacterization
