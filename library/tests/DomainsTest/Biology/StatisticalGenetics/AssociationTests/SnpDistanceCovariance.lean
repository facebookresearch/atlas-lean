/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.SnpDistanceCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Checks for the SNP distance-covariance statistic and its marginal weights -/

open Domains.Biology.StatisticalGenetics.SnpDistanceCovariance
open MathlibExt.Biology.PopulationGenetics.CoalescentFStatistics (doubleCenter)

example (d : GenotypeMetric) (g : Fin 0 → Fin 3 × Fin 3) : sampleDCovSq d g = 0 := by
  simp [sampleDCovSq]

example (d : GenotypeMetric) {n : ℕ} (y : Fin n → Fin 3) :
    sampleDCovSq d (fun i => (1, y i)) = 0 := by
  cases d <;> simp [sampleDCovSq, doubleCenter, GenotypeMetric.distance]

-- Opposite homozygotes at both SNPs: the Euclidean distances double at each locus.
example : sampleDCovSq .discrete ![(0, 0), (2, 2)] = 1 / 4 := by
  norm_num [sampleDCovSq, doubleCenter, GenotypeMetric.distance, Fin.sum_univ_two]

example : sampleDCovSq .euclidean ![(0, 0), (2, 2)] = 1 := by
  norm_num [sampleDCovSq, doubleCenter, GenotypeMetric.distance, Fin.sum_univ_two]

-- With the heterozygote missing only the larger weight survives.
example : weight .discrete ![1 / 2, 0, 1 / 2] 0 = 1 / 2 ∧
    weight .euclidean ![1 / 2, 0, 1 / 2] 0 = 1 := by
  norm_num [weight, Fin.sum_univ_three, Real.sqrt_div]

example (d : GenotypeMetric) : weight d ![1 / 2, 0, 1 / 2] 1 = 0 := by
  cases d <;> norm_num [weight, Fin.sum_univ_three, Real.sqrt_div]

example (d : GenotypeMetric) (i : Fin 2) : weight d ![0, 1, 0] i = 0 := by
  cases d <;> norm_num [weight, Fin.sum_univ_three]

example : weight .discrete ![1 / 3, 1 / 3, 1 / 3] 0 *
    weight .discrete ![1 / 3, 1 / 3, 1 / 3] 1 = 1 / 9 := by
  rw [weight_mul _ _ (by norm_num [Fin.sum_univ_three])]
  norm_num
