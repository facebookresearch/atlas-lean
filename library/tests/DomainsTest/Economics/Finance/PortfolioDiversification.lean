/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.PortfolioDiversification
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Tests for portfolio diversification

On four equally likely outcomes, two centered returns of variances `1` and `4` are
uncorrelated. Their equal-weight portfolio has variance `5/4`; after padding with
zero returns its variance tends to zero. Replacing the second return by twice the
first gives correlated returns; signed weights `-1, 2` give portfolio variance `9`,
not the diagonal-only value `17`.
-/

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathlibExtTest.Economics.Finance.PortfolioDiversification

open MathlibExt.Economics.Finance.PortfolioReturn (portfolio_variance_and_diversification)

private noncomputable def uniformFour : Measure (Fin 4) := (1 / (4 : ℝ≥0∞)) • Measure.count

local instance : IsProbabilityMeasure uniformFour where
  measure_univ := by
    norm_num [uniformFour, smul_apply, Measure.count_univ]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_four (f : Fin 4 → ℝ) :
    (∫ ω, f ω ∂uniformFour) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp [uniformFour, integral_smul_measure, integral_count, Fin.sum_univ_succ]
  ring

private lemma variance_four (f : Fin 4 → ℝ) :
    Var[f; uniformFour] =
      ((f 0 - uniformFour[f]) ^ 2 + (f 1 - uniformFour[f]) ^ 2 +
        (f 2 - uniformFour[f]) ^ 2 + (f 3 - uniformFour[f]) ^ 2) / 4 := by
  rw [variance_eq_integral (MemLp.of_discrete (p := 2)).aemeasurable, integral_four]

private noncomputable def x : Fin 4 → ℝ := ![1, 1, -1, -1]
private noncomputable def y : Fin 4 → ℝ := ![2, -2, 2, -2]
private noncomputable def z : Fin 4 → ℝ := ![2, 2, -2, -2]

private lemma var_x : Var[x; uniformFour] = 1 := by
  norm_num [variance_four, integral_four, x]

private lemma var_y : Var[y; uniformFour] = 4 := by
  norm_num [variance_four, integral_four, y]

private lemma cov_xy : cov[x, y; uniformFour] = 0 := by
  norm_num [covariance, integral_four, x, y]

private noncomputable def returns (i : ℕ) : Fin 4 → ℝ :=
  if i = 0 then x else if i = 1 then y else 0

private noncomputable def V (n : ℕ) : ℝ :=
  Var[fun ω => ∑ i ∈ range n, (1 / (n : ℝ)) * returns i ω; uniformFour]

example : V 0 = 0 := by
  norm_num [V, variance_four, integral_four]

example : V 1 = Var[returns 0; uniformFour] ∧ V 1 = 1 := by
  simp [V, returns, var_x]

example : V 2 = (Var[returns 0; uniformFour] + Var[returns 1; uniformFour]) / 4 ∧
    V 2 = 5 / 4 ∧ V 2 ≤ (2 : ℝ) ^ 2 / 2 := by
  have hv : V 2 = 5 / 4 := by
    norm_num [V, variance_four, integral_four, Finset.sum_range_succ, returns, x, y]
  norm_num [hv, returns, var_x, var_y]

private lemma portfolio_tail (n : ℕ) (hn : 2 ≤ n) : V n = (1 / (n : ℝ)) ^ 2 * 5 := by
  have hsum (ω : Fin 4) : (∑ i ∈ range n, returns i ω) = x ω + y ω := by
    calc
      _ = ∑ i ∈ range 2, returns i ω := by
        symm
        refine sum_subset (range_mono hn) fun i _ hi => ?_
        have hi' : 2 ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
        simp [returns, show i ≠ 0 by omega, show i ≠ 1 by omega]
      _ = _ := by norm_num [Finset.sum_range_succ, returns]
  have hvar : Var[fun ω => x ω + y ω; uniformFour] = 5 := by
    norm_num [variance_four, integral_four, x, y]
  simp only [V, ← mul_sum, hsum, variance_const_mul, hvar]

example : Tendsto V atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ 2 * 5) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const 5
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn using (portfolio_tail n hn).symm

-- Correlated returns: compute the variance and the entire quadratic form separately.
private noncomputable def correlatedReturns : Fin 2 → Fin 4 → ℝ := ![x, z]
private noncomputable def signedWeights : Fin 2 → ℝ := ![-1, 2]

private lemma signed_variance :
    Var[fun ω => ∑ i, signedWeights i * correlatedReturns i ω; uniformFour] = 9 := by
  norm_num [Fin.sum_univ_two, variance_four, integral_four, signedWeights, correlatedReturns, x, z]

example : signedWeights ⬝ᵥ
    (Matrix.of (fun i j => cov[correlatedReturns i, correlatedReturns j; uniformFour]) *ᵥ
      signedWeights) = 9 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, covariance, integral_four,
    signedWeights, correlatedReturns, x, z]

-- Apply the quadratic form identity with a negative weight and nonzero cross covariance.
example : signedWeights ⬝ᵥ
    (MathlibExt.Probability.Finance.PortfolioVariance.covMatrix uniformFour correlatedReturns *ᵥ
      signedWeights) = 9 :=
  ((portfolio_variance_and_diversification (μ := uniformFour)).1 2 (by decide)
    correlatedReturns (fun _ => MemLp.of_discrete) signedWeights).symm.trans signed_variance

-- Exercise the exact formula as well as the bound and limit on the uncorrelated model.
example : V 2 = 5 / 4 ∧ (∀ n, 0 < n → V n ≤ (2 : ℝ) ^ 2 / n) ∧ Tendsto V atTop (𝓝 0) := by
  have hcov (i j : ℕ) (hij : i ≠ j) : cov[returns i, returns j; uniformFour] = 0 := by
    by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
      by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
      simp_all [returns, cov_xy, covariance_comm y x]
  have hbound (i : ℕ) : Var[returns i; uniformFour] ≤ (2 : ℝ) ^ 2 := by
    by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
      norm_num [returns, hi, hi', var_x, var_y, variance_zero]
  obtain ⟨hn, hlim⟩ := (portfolio_variance_and_diversification (μ := uniformFour)).2
    returns 2 (fun _ => MemLp.of_discrete) hcov hbound
  refine ⟨?_, fun n hp => (hn n hp).2, hlim⟩
  have h₂ := (hn 2 (by decide)).1
  change V 2 = _ at h₂
  norm_num [Finset.sum_range_succ, returns, var_x, var_y] at h₂
  exact h₂

end MathlibExtTest.Economics.Finance.PortfolioDiversification
