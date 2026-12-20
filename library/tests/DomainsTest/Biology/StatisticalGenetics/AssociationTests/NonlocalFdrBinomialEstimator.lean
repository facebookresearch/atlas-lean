/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator

/-!
# Tests for the confidence-posterior median estimator of the nonlocal false discovery rate

One feature, `N = 1`, with prior null probability `π₀ = 9/10`, and a rejection region that holds
the statistic with probability `Π₀ = 3/5` under the null and `Π₁ = 9/10` under the alternative.
The region holds it with probability `Π = 63/100`, and its nonlocal false discovery rate is
`Φ = (27/50) / (63/100) = 6/7`.

* The plug-in estimate `Φ̂(x) = min(Π₀ / (x / N), 1)` (the source's maximum-likelihood
  estimate), read as `1` at `x = 0`, is `3/5 < Φ` at `x = 1`. It has
  `Pr(Φ̂(X) ≥ Φ) = Pr(X = 0) = 37/100 < 1/2`: it is not median conservative here.
* For `N = 1`, `S₁(1/2; 1) = 1/2`, so the inverse property gives `S₁⁻¹(1/2; 1) = 1/2` and
  `Φ̃₁(1) = min(6/5, 1) = 1`. At `x = 0`, `S₁(0; 0) ≥ 1/2` gives `S₁⁻¹(1/2; 0) = 0` and the cap
  `Φ̃₁(0) = 1`. The confidence-posterior median is `1 ≥ Φ` at both counts.
* The median-conservatism theorem applies to these values.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open Domains.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator

/-- The success probability `Π = 63/100` of the example. -/
noncomputable def p63 : I := ⟨63 / 100, by norm_num, by norm_num⟩

/-- The success probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The plug-in estimate `min(Π₀ / (x / N), 1)` of the nonlocal false discovery rate, read as `1`
at `x = 0`. -/
noncomputable def mle (N : ℕ) (P₀ : ℝ) (x : ℕ) : ℝ :=
  if x = 0 then 1 else min (P₀ / (x / N)) 1

/-- The nonlocal false discovery rate of the example is `6/7`. -/
theorem nonlocalFdr_example : (9 / 10 : ℝ) * (3 / 5) / (p63 : ℝ) = 6 / 7 := by
  norm_num [p63]

/-- The plug-in estimate is at least `Φ` only at `x = 0`, which has probability
`37/100 < 1/2`. -/
theorem measureReal_le_mle_example :
    (binomial 1 p63).real {x | (9 / 10 : ℝ) * (3 / 5) / p63 ≤ mle 1 (3 / 5) x} = 37 / 100 ∧
      (37 / 100 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  have hset : {x | (9 / 10 : ℝ) * (3 / 5) / p63 ≤ mle 1 (3 / 5) x} = {0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonlocalFdr_example]
    rcases x with _ | x
    · norm_num [mle]
    · have hle : mle 1 (3 / 5) (x + 1) ≤ 3 / 5 := by
        simp only [mle, Nat.succ_ne_zero, ↓reduceIte]
        refine (min_le_left _ _).trans ?_
        rw [Nat.cast_one, div_one]
        exact div_le_self (by norm_num) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le x))
      simp only [Nat.succ_ne_zero, iff_false, not_le]
      linarith
  rw [hset, binomial_real_zero]
  norm_num [p63]

/-- Median conservatism of the confidence-posterior median for the example. -/
theorem half_le_measureReal_example :
    1 / 2 ≤ (binomial 1 p63).real
      {x | (9 / 10 : ℝ) * (3 / 5) / p63 ≤ confidencePosteriorMedian 1 1 (3 / 5) x} :=
  half_le_measureReal_nonlocalFdr_le_confidencePosteriorMedian (P₁ := 9 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num [p63])

/-- For one trial, `S₁(1/2; 1) = 1/2`. -/
theorem binomialSignificance_half : binomialSignificance 1 1 half 1 = 1 / 2 := by
  have hIoi : (binomial 1 half).real (Set.Ioi 1) = 0 := by
    have hcompl : (Set.Ioi 1 : Set ℕ) = ({0} ∪ {1})ᶜ := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      measureReal_union (by simp) MeasurableSet.of_discrete, binomial_real_zero,
      binomial_real_self]
    norm_num [half]
  rw [binomialSignificance, hIoi, binomial_real_self]
  norm_num [half]

/-- For one trial, `S₁⁻¹(1/2; 1) = 1/2`, from the inverse property. -/
theorem binomialSignificanceInv_half : binomialSignificanceInv 1 1 (1 / 2) 1 = 1 / 2 := by
  have h := binomialSignificanceInv_binomialSignificance (N := 1) (x := 1) ⟨zero_le_one, le_rfl⟩
    (Or.inr ⟨one_pos, one_pos, le_rfl⟩) half
  rwa [binomialSignificance_half] at h

/-- At `x = 1` the confidence-posterior median is `min(6/5, 1) = 1`. -/
theorem confidencePosteriorMedian_one : confidencePosteriorMedian 1 1 (3 / 5) 1 = 1 := by
  rw [confidencePosteriorMedian, binomialSignificanceInv_half]
  norm_num

/-- At `x = 0` the inverse significance is `0` and the confidence-posterior median is the cap
`1`. -/
theorem confidencePosteriorMedian_zero : confidencePosteriorMedian 1 1 (3 / 5) 0 = 1 := by
  have hinv : binomialSignificanceInv 1 1 (1 / 2) 0 = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨0, ?_, rfl⟩) (Real.sInf_nonneg ?_)
    · rintro _ ⟨q, -, rfl⟩
      exact q.2.1
    · rw [Set.mem_ofPred_eq, binomialSignificance, binomial_real_zero, one_mul]
      have := measureReal_nonneg (μ := binomial 1 (0 : I)) (s := Set.Ioi 0)
      norm_num at this ⊢
    · rintro _ ⟨q, -, rfl⟩
      exact q.2.1
  simp only [confidencePosteriorMedian, hinv, ↓reduceIte]

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.NonlocalFdrBinomialEstimator
