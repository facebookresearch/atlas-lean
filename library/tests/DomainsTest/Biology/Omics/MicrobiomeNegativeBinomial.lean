/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.MicrobiomeNegativeBinomial
import Mathlib.Tactic.NormNum

/-!
# Tests for the negative binomial law of microbiome counts

At size factor `2`, mean relative abundance `3` and dispersion `1 / 2` the count is negative
binomial with mean `6` and size `2`.
-/

open ProbabilityTheory MathlibExt.Biology.Epidemiology.Superspreading
open Domains.Biology.Omics.MicrobiomeCountModel

namespace DomainsTest.Biology.Omics.MicrobiomeNegativeBinomial

-- One read has probability `2 (2 / 8)² (6 / 8) = 3 / 32`.
example : (countLaw 2 3 (1 / 2)).real {1} = 3 / 32 := by
  rw [((negBinomial_microbiomeCounts (μ := 3) (φ := 1 / 2) (by norm_num) (by norm_num)).1 2
    two_pos).2.1 (by norm_num) 1, nbPmf]
  norm_num [Ring.choose_one_right]

-- The variance `24` exceeds the variance `6` of a Poisson count with the same mean.
example : Var[fun k : ℕ => (k : ℝ); countLaw 2 3 (1 / 2)] = 24 := by
  rw [((negBinomial_microbiomeCounts (μ := 3) (φ := 1 / 2) (by norm_num) (by norm_num)).1 2
    two_pos).2.2.2.2.1]
  norm_num

-- Without dispersion the count is Poisson and the variance of the proportion tends to `0`.
example : countLaw 2 3 0 = poissonMeasure 6 := by
  rw [((negBinomial_microbiomeCounts (μ := 3) (φ := 0) (by norm_num) le_rfl).1 2
    two_pos).2.2.1 rfl]
  norm_num

example : Filter.Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s 3 0]) Filter.atTop
    (nhds 0) := by
  simpa using (negBinomial_microbiomeCounts (μ := 3) (φ := 0) (by norm_num) le_rfl).2.2.1

end DomainsTest.Biology.Omics.MicrobiomeNegativeBinomial
