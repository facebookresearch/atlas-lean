/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.NNLIFBlowUp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for excitatory NNLIF blow-up

The private lemma `DomainsTest.Biology.Neuroscience.NNLIFBlowUp.concrete_coefficients`
verifies a coefficient specialization. Its two corollaries specialize
`WantedExt.Biology.NNLIFBlowUpWanted.not_exists_globalWeakSolution` to reset zero,
threshold one, connectivity two and diffusion `1 + N`. The initial exponential moment
is tested both at the concentration threshold and strictly above it. A uniform density
on `[-1, 0)` supplies a concrete initial datum of mass one and verifies the exponential
concentration condition for reset `-1` and threshold `0`.

## References

M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy
Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience
1 (2011), 7, Definition 2.1 and Theorem 2.2, https://doi.org/10.1186/2190-8567-1-7;
preprint arXiv:1010.4683, https://doi.org/10.48550/arXiv.1010.4683.
-/

public section

namespace DomainsTest.Biology.Neuroscience.NNLIFBlowUp

open MeasureTheory WantedExt.Biology.NNLIFBlowUpWanted

private lemma concrete_coefficients (p₀ : ℝ → ℝ)
    (hn : ∀ᵐ v ∂volume.restrict (Set.Iio 1), 0 ≤ p₀ v)
    (hi : IntegrableOn p₀ (Set.Iio 1))
    (hm : ∫ v in Set.Iio 1, p₀ v = 1)
    (hc : (Real.exp 2 - 1) / 4 ≤ ∫ v in Set.Iio 1, Real.exp (2 * v) * p₀ v) :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ),
      IsGlobalWeakSolution 0 1 (fun v n => -v + 2 * n) (fun n => 1 + n) p₀ p N := by
  apply not_exists_globalWeakSolution 0 1 2 1 2
    (fun v n => -v + 2 * n) (fun n => 1 + n) p₀
    (by norm_num) (by norm_num) (by norm_num)
  · intro v hv n hn
    linarith
  · intro n hn
    linarith
  · norm_num
  · exact hn
  · exact hi
  · exact hm
  · convert hc using 1
    norm_num

example (p₀ : ℝ → ℝ)
    (hn : ∀ᵐ v ∂volume.restrict (Set.Iio 1), 0 ≤ p₀ v)
    (hi : IntegrableOn p₀ (Set.Iio 1))
    (hm : ∫ v in Set.Iio 1, p₀ v = 1)
    (hc : (∫ v in Set.Iio 1, Real.exp (2 * v) * p₀ v) = (Real.exp 2 - 1) / 4) :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ),
      IsGlobalWeakSolution 0 1 (fun v n => -v + 2 * n) (fun n => 1 + n) p₀ p N := by
  exact concrete_coefficients p₀ hn hi hm hc.ge

example (p₀ : ℝ → ℝ)
    (hn : ∀ᵐ v ∂volume.restrict (Set.Iio 1), 0 ≤ p₀ v)
    (hi : IntegrableOn p₀ (Set.Iio 1))
    (hm : ∫ v in Set.Iio 1, p₀ v = 1)
    (hc : (Real.exp 2 - 1) / 4 < ∫ v in Set.Iio 1, Real.exp (2 * v) * p₀ v) :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ),
      IsGlobalWeakSolution 0 1 (fun v n => -v + 2 * n) (fun n => 1 + n) p₀ p N := by
  exact concrete_coefficients p₀ hn hi hm hc.le

example :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ),
      IsGlobalWeakSolution (-1) 0 (fun v n => -v + 2 * n) (fun n => 1 + n)
        ((Set.Ico (-1 : ℝ) 0).indicator (fun _ => 1)) p N := by
  let p₀ := (Set.Ico (-1 : ℝ) 0).indicator (fun _ => (1 : ℝ))
  have hs : Set.Ico (-1 : ℝ) 0 ∩ Set.Iio 0 = Set.Ico (-1 : ℝ) 0 :=
    Set.inter_eq_left.mpr (fun _ hv => hv.2)
  have hn : ∀ᵐ v ∂volume.restrict (Set.Iio 0), 0 ≤ p₀ v := by
    filter_upwards with v
    by_cases hv : v ∈ Set.Ico (-1 : ℝ) 0 <;> simp [p₀, hv]
  have hi : IntegrableOn p₀ (Set.Iio 0) := by
    apply (integrableOn_indicator_iff measurableSet_Ico.nullMeasurableSet).mpr
    rw [hs]
    exact (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hm : (∫ v in Set.Iio 0, p₀ v) = 1 := by
    dsimp [p₀]
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, hs]
    norm_num
  have he : (∫ v in Set.Iio 0, Real.exp v * p₀ v) = 1 - Real.exp (-1) := by
    have hf : (fun v => Real.exp v * p₀ v) = (Set.Ico (-1 : ℝ) 0).indicator Real.exp := by
      funext v
      by_cases hv : v ∈ Set.Ico (-1 : ℝ) 0 <;> simp [p₀, hv]
    rw [hf, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, hs,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      integral_exp, Real.exp_zero]
  apply not_exists_globalWeakSolution (-1) 0 2 1 1
    (fun v n => -v + 2 * n) (fun n => 1 + n) p₀
    (by norm_num) (by norm_num) (by norm_num)
  · intro v hv n hn
    linarith
  · intro n hn
    linarith
  · norm_num
  · exact hn
  · exact hi
  · exact hm
  · have hc : (1 - Real.exp (-1)) / 2 ≤ ∫ v in Set.Iio 0, Real.exp v * p₀ v := by
      rw [he]
      have hh : Real.exp (-1) < 1 := by
        simp
      linarith
    simpa using hc

end DomainsTest.Biology.Neuroscience.NNLIFBlowUp
