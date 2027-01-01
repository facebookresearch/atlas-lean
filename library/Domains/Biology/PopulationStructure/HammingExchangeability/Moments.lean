/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationStructure.HammingExchangeability.Null
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fixed-margin mean and finite mismatch moments -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

@[expose] public section

namespace Domains.Biology.PopulationStructure.HammingExchangeability

/-- Mismatch indicator as a real number, so sums give Hamming counts.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1](https://arxiv.org/abs/2109.15261v3). -/
def mismatch (a b : Bool) : ℝ := if a ≠ b then 1 else 0

/-- Hamming counts decompose exactly across single-column mismatch indicators.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1 and equation (4)](https://arxiv.org/abs/2109.15261v3).

This is the indicator-sum form of the existing Hamming distance. -/
theorem distance_eq_sum {N P : ℕ} (X : Array N P) (i j : Fin N) :
    distance X i j = ∑ p, mismatch (X i p) (X j p) := by
  unfold distance mismatch hammingDist
  exact (Finset.sum_boole (fun p => X i p ≠ X j p) Finset.univ).symm

private def bit (a : Bool) : ℝ := if a then 1 else 0

/-- A column with `c` ones contributes exactly `c*(N-c)` unordered mismatches,
including zero for either monomorphic column.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3).

Each mismatch joins a one row to a zero row. Count both orientations and divide by two. -/
theorem sum_mismatch_eq {N : ℕ} (x : Fin N → Bool) :
    (∑ e : Edge N, mismatch (x e.1.1) (x e.1.2)) = (ones x : ℝ) * ((N : ℝ) - ones x) := by
  have hb : (∑ i, bit (x i)) = (ones x : ℝ) := by simp [bit, ones]
  have hz : (∑ i, (1 - bit (x i))) = (N : ℝ) - ones x := by
    rw [Finset.sum_sub_distrib, hb]
    simp
  have h (i j : Fin N) : mismatch (x i) (x j) =
      bit (x i) * (1 - bit (x j)) + (1 - bit (x i)) * bit (x j) := by
    cases hi : x i <;> cases hj : x j <;> norm_num [mismatch, bit, hi, hj]
  have he := sum_all_pairs_eq N (fun i j => mismatch (x i) (x j))
    (fun i j => by cases x i <;> cases x j <;> rfl)
    (fun i => by simp [mismatch])
  have hall : (∑ i, ∑ j, mismatch (x i) (x j)) =
      2 * (ones x : ℝ) * ((N : ℝ) - ones x) := by
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hb, hz]
    ring
  rw [hall] at he
  linarith

/-- Once the column counts are fixed, the mean Hamming distance is deterministic.
This identity does not invoke independence between features or between rows.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (5) and fixed-margin null](https://arxiv.org/abs/2109.15261v3).

Use the contribution `c*(N-c)` from each column and divide by the number of pairs. -/
theorem center_eq_margins {N P : ℕ} (X : Array N P) :
    center X = (∑ p, (margins X p : ℝ) * ((N : ℝ) - margins X p)) / (N.choose 2) := by
  unfold center pairMean
  simp only [distance_eq_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => sum_mismatch_eq (fun i => X i j)

/-- Centering is unchanged by resampling under the column-permutation null. Thus the
centered distance vector is the sum of individually centered column vectors.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (5) and §2.2](https://arxiv.org/abs/2109.15261v3).

Only the invariant column counts enter the centering term. -/
theorem center_shuffle {N P : ℕ} (X : Array N P) (σ : Permutations N P) :
    center (shuffle X σ) = center X := by
  simp only [center_eq_margins, margins_shuffle]

/-- In the one-informative-column case (or any other case with all distances binary),
`V` is the Bernoulli variance of the pair distances divided by feature count.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (4)](https://arxiv.org/abs/2109.15261v3).

For binary distances the second raw moment equals the first. -/
theorem statistic_of_binary_distances {N P : ℕ} (X : Array N P) (hN : 2 ≤ N)
    (hb : ∀ i j, distance X i j = 0 ∨ distance X i j = 1) :
    statistic X = (center X - center X ^ 2) / P := by
  have he (i j : Fin N) : distance X i j ^ 2 = distance X i j := by
    rcases hb i j with h | h <;> norm_num [h]
  simp only [statistic_raw_moments X hN, he, center]

/-- Under independent mismatch indicators along features, the mean total distance
is the sum of mismatch probabilities, and the variance is the sum of Bernoulli
variances. The result is conditional on the indicated probability law: the raw
array need not have unconditionally independent columns.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1 and §2.2](https://arxiv.org/abs/2109.15261v3).

This finite identity is derived from additivity and vanishing cross covariance. -/
theorem independent_mismatch_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : ℕ} (I : Fin P → Ω → ℝ)
    (hi : ∀ p, MemLp (I p) 2 μ) (hint : ∀ p, Integrable (I p) μ)
    (hb : ∀ p, ∀ᵐ ω ∂μ, I p ω = 0 ∨ I p ω = 1)
    (hind : ∀ p q, p ≠ q → IndepFun (I p) (I q) μ) :
    (∫ ω, (∑ p, I p ω) ∂μ) = ∑ p, ∫ ω, I p ω ∂μ ∧
    variance (fun ω => ∑ p, I p ω) μ =
      ∑ p, (∫ ω, I p ω ∂μ) * (1 - ∫ ω, I p ω ∂μ) := by
  refine ⟨integral_finsetSum _ (fun p _ => hint p), ?_⟩
  have hcalc (p : Fin P) : variance (I p) μ =
      (∫ ω, I p ω ∂μ) * (1 - ∫ ω, I p ω ∂μ) := by
    have he : I p ^ 2 =ᵐ[μ] I p := by
      filter_upwards [hb p] with ω h
      change (I p ω) ^ 2 = I p ω
      rcases h with h | h <;> norm_num [h]
    rw [variance_eq_sub (hi p), integral_congr_ae he]
    ring
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun p _ => hi p)
    (fun p _ q _ hpq => hind p q hpq)
  simp only [hcalc] at hv
  have hsum : (∑ p, I p) = fun ω => ∑ p, I p ω := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hsum] at hv
  exact hv

end Domains.Biology.PopulationStructure.HammingExchangeability
