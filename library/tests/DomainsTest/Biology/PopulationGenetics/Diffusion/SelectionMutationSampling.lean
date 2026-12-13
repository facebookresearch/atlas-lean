/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling

/-!
# Tests for the selection–mutation sample frequency spectrum

* Non-vacuity: the stationary law with `α = β = 1`, `γ = 3` is a probability measure.
* Normalization: for `α, β > 0` and every `γ`, the closed form sums to one over `k = 0, …, n` (a
  nontrivial identity of Kummer functions, obtained here from the probabilistic statement).
* Cross-check at `γ = 0`, for `α, β > 0`, with the independent beta-binomial evidence of `Cslib`'s
  beta-binomial model (`binomialKernel_comp_betaMeasure`).
* Exact small cases: `α = β = 1`, `γ = 0`, `n = 2` gives `p_k = 1 / 3`, and the likelihood of
  the counts `(0, 2)` at two independent loci is `1 / 9`.
-/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling
open Cslib.MachineLearning.Bayesian

/-- Non-vacuity: the stationary law with `α = β = 1`, `γ = 3` is a probability measure. -/
example : IsProbabilityMeasure (selectionMutationStationaryLaw (3 / 2) 1 1) :=
  isProbabilityMeasure_selectionMutationStationaryLaw _ one_pos one_pos

/-- Normalization: `∑_{k = 0}^{n} p_k = 1` for all `α, β > 0` and every real `γ`. -/
theorem sum_selectionMutationSpectrum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), selectionMutationSpectrum α β γ n k = 1 := by
  have := isProbabilityMeasure_selectionMutationStationaryLaw (γ / 2) hβ hα
  set P := binomialKernel n ∘ₘ selectionMutationStationaryLaw (γ / 2) β α with hP
  have hmain := (sampleSpectrum_selectionMutationStationaryLaw hα hβ γ n).1
  have hk0 : ∀ k : ℕ, n < k → P {k} = 0 := fun k hk => by
    have h := hmain k
    rw [selectionMutationSpectrum, Nat.choose_eq_zero_of_lt hk] at h
    simp only [Nat.cast_zero, zero_mul, zero_div] at h
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top P _)
  have hcompl : P ((Finset.range (n + 1) : Set ℕ))ᶜ = 0 := by
    rw [← Set.biUnion_of_singleton ((Finset.range (n + 1) : Set ℕ))ᶜ,
      measure_biUnion_null_iff (Set.to_countable _)]
    intro k hk
    simp only [mem_compl_iff, Finset.coe_range, mem_Iio, not_lt] at hk
    exact hk0 k (by omega)
  simp_rw [← hmain]
  rw [sum_measureReal_singleton, measureReal_def,
    (prob_compl_eq_zero_iff (Finset.measurableSet _)).mp hcompl, ENNReal.toReal_one]

/-- For `α, β > 0` and `γ = 0` the closed form agrees with the evidence
`C(n, k) B(β + k, α + n - k) / B(β, α)` of the independent beta-binomial development
(`binomialKernel_comp_betaMeasure`). -/
example {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n k : ℕ) :
    selectionMutationSpectrum α β 0 n k =
      n.choose k * (beta (β + k) (α + (n - k : ℕ)) / beta β α) := by
  have h1 := (sampleSpectrum_selectionMutationStationaryLaw hα hβ 0 n).1 k
  rw [zero_div, selectionMutationStationaryLaw_zero hβ hα] at h1
  rw [← h1, measureReal_def, binomialKernel_comp_betaMeasure hβ hα, ENNReal.toReal_ofReal]
  have := beta_pos hβ hα
  have := beta_pos (α := β + k) (β := α + (n - k : ℕ)) (by positivity) (by positivity)
  positivity

/-- Uniform stationary frequency (`α = β = 1`, `γ = 0`): each count `k ≤ 2` of a sample of two
has probability `p_k = 1 / 3`. -/
theorem selectionMutationSpectrum_one_one_zero_two (k : ℕ) (hk : k ≤ 2) :
    selectionMutationSpectrum 1 1 0 2 k = 1 / 3 := by
  rw [selectionMutationSpectrum_zero]
  interval_cases k <;>
    norm_num [betaBinomialPMF, ascPochhammer_succ_eval, Nat.choose]

/-- Likelihood of the counts `(0, 2)` of `U` at two independent loci, for `α = β = 1`, `γ = 0`
and samples of two: `p_0 p_2 = 1 / 9`. -/
example : (Measure.pi fun _ : Fin 2 =>
    binomialKernel 2 ∘ₘ selectionMutationStationaryLaw (0 / 2) 1 1).real {![0, 2]} = 1 / 9 := by
  rw [(sampleSpectrum_selectionMutationStationaryLaw one_pos one_pos 0 2).2.2.2.1 2 ![0, 2]
    (by intro i; fin_cases i <;> simp)]
  have h0 : (Finset.univ.filter fun i : Fin 2 => (![0, 2] : Fin 2 → ℕ) i = 0).card = 1 := by
    decide
  have h1 : (Finset.univ.filter fun i : Fin 2 => (![0, 2] : Fin 2 → ℕ) i = 1).card = 0 := by
    decide
  have h2 : (Finset.univ.filter fun i : Fin 2 => (![0, 2] : Fin 2 → ℕ) i = 2).card = 1 := by
    decide
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, h0, h1, h2,
    selectionMutationSpectrum_one_one_zero_two 0 (by norm_num),
    selectionMutationSpectrum_one_one_zero_two 2 le_rfl]
  norm_num

/-- The count of `M` has the relabeled spectrum: with `α = β = 1`, `γ = 0`, `n = 2`, each count
`j ≤ 2` of `M` has probability `1 / 3`. -/
example (j : ℕ) (hj : j ≤ 2) :
    ((binomialKernel 2 ∘ₘ selectionMutationStationaryLaw (0 / 2) 1 1).map
      (fun k => 2 - k)).real {j} = 1 / 3 := by
  rw [(sampleSpectrum_selectionMutationStationaryLaw one_pos one_pos 0 2).2.1 j, neg_zero,
    selectionMutationSpectrum_one_one_zero_two j hj]

end DomainsTest.Biology.PopulationGenetics.Diffusion.SelectionMutationSampling
