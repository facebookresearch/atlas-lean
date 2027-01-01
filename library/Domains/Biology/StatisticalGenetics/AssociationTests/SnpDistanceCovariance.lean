/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.CoalescentFStatistics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample distance covariance for pairs of SNPs

The sample statistic and marginal weights use either discrete or Euclidean distances between
minor allele counts. The product of the weights is a constant times the product of the three
marginal probabilities.
-/

@[expose] public section

open MathlibExt.Biology.PopulationGenetics.CoalescentFStatistics (doubleCenter)

namespace Domains.Biology.StatisticalGenetics.SnpDistanceCovariance

/-- **Choice of genotype metric.** The two choices for the SNP distance-covariance test are
the discrete metric and the Euclidean metric on minor allele counts. -/
inductive GenotypeMetric where
  | discrete
  | euclidean

/-- **Distance between genotypes.** For minor allele counts in $\{0,1,2\}$ the discrete
distance is the indicator of unequal counts. The Euclidean distance is the absolute difference.

Source: [F. Castro-Prado et al., *Testing for genetic interactions in complex disease with
distance correlation* (arXiv:2012.05285v3, §§3.1–3.2)][castroPrado2026interactions]
(not read; unverified). -/
noncomputable def GenotypeMetric.distance (d : GenotypeMetric) (i j : Fin 3) : ℝ :=
  match d with
  | .discrete => if i = j then 0 else 1
  | .euclidean => |(i.val : ℝ) - j.val|

/-- **Squared sample distance covariance for two SNPs.** For $n$ pairs of minor allele counts,
form each locus's matrix of pairwise distances with the same metric at both loci. Replace each
entry by the row mean plus the column mean minus the entry and the grand mean. The statistic
is the sum of the entrywise products of the two resulting matrices divided by $n^2$, with
value zero for the empty sample.

Source: [F. Castro-Prado et al., *Testing for genetic interactions in complex disease with
distance correlation* (arXiv:2012.05285v3, §§3.1–3.2)][castroPrado2026interactions]
(not read; unverified). -/
noncomputable def sampleDCovSq (d : GenotypeMetric) {n : ℕ} (g : Fin n → Fin 3 × Fin 3) : ℝ :=
  let x := doubleCenter fun i j => d.distance (g i).1 (g j).1
  let y := doubleCenter fun i j => d.distance (g i).2 (g j).2
  (∑ i, ∑ j, x i j * y i j) / (n : ℝ) ^ 2

/-- **Marginal weights for the SNP distance-covariance test.** For genotype probabilities
$p_0,p_1,p_2$ the discrete metric uses $s=(1-\sum_j p_j^2)/2$ and $c=3$. The Euclidean metric
uses $s=p_0(1-p_0)+p_2(1-p_2)$ and $c=4$. The weights are $s\pm\sqrt{s^2-cp_0p_1p_2}$,
with the plus sign at index zero. The formula extends to arbitrary real inputs by taking the
square root of a negative number to be zero.

Source: [F. Castro-Prado et al., *Testing for genetic interactions in complex disease with
distance correlation* (arXiv:2012.05285v3, §§3.1–3.2, Theorems 3.1–3.2 and Corollary
3.3)][castroPrado2026interactions] (not read; unverified). -/
noncomputable def weight (d : GenotypeMetric) (p : Fin 3 → ℝ) (a : Fin 2) : ℝ :=
  let s := match d with
    | .discrete => (1 - ∑ j, p j ^ 2) / 2
    | .euclidean => p 0 * (1 - p 0) + p 2 * (1 - p 2)
  let c : ℝ := match d with
    | .discrete => 3
    | .euclidean => 4
  let r := Real.sqrt (s ^ 2 - c * p 0 * p 1 * p 2)
  if a = 0 then s + r else s - r

private theorem mul_roots (s t : ℝ) (h : 0 ≤ s ^ 2 - t) :
    (s + Real.sqrt (s ^ 2 - t)) * (s - Real.sqrt (s ^ 2 - t)) = t := by
  rw [← sq_sub_sq, Real.sq_sqrt h, sub_sub_cancel]

/-- **Product of the two marginal weights.** For three real numbers summing to one, the product
of the weights is three times their product for the discrete metric and four times their
product for the Euclidean metric. -/
theorem weight_mul (d : GenotypeMetric) (p : Fin 3 → ℝ) (hp : ∑ i, p i = 1) :
    weight d p 0 * weight d p 1 =
      (match d with | .discrete => 3 | .euclidean => 4 : ℝ) * p 0 * p 1 * p 2 := by
  rw [Fin.sum_univ_three] at hp
  have h : p 2 = 1 - p 0 - p 1 := by rw [← hp]; ring
  cases d <;> simp only [weight, Fin.sum_univ_three, ite_true, one_ne_zero, ite_false]
  · apply mul_roots
    -- With x, y, z the three pair products, the radicand is half the sum of squared gaps.
    rw [show ((1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) / 2) ^ 2 - 3 * p 0 * p 1 * p 2 =
      ((p 0 * p 1 - p 1 * p 2) ^ 2 + (p 1 * p 2 - p 2 * p 0) ^ 2 +
        (p 2 * p 0 - p 0 * p 1) ^ 2) / 2 by rw [h]; ring]
    positivity
  · apply mul_roots
    rw [show (p 0 * (1 - p 0) + p 2 * (1 - p 2)) ^ 2 - 4 * p 0 * p 1 * p 2 =
      (p 0 * p 1 - p 1 * p 2) ^ 2 + 4 * (p 0 * p 2) ^ 2 by rw [h]; ring]
    positivity

end Domains.Biology.StatisticalGenetics.SnpDistanceCovariance
