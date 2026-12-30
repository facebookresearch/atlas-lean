/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DNdScvShrinkage
import Mathlib.Tactic.NormNum

/-!
# Tests for the gamma–Poisson shrinkage of the gene mutation rate in dNdScv
-/

namespace DomainsTest.Biology.CancerGenomics.DNdScvShrinkage

open Domains.Biology.CancerGenomics.DNdScvShrinkage

-- A regression prediction `2` with overdispersion `4` gives the prior shape `4` and rate `2`.
example : priorParams 2 4 = (4, 2) := by
  norm_num [priorParams]

-- With shape `2` and rate `1`, three synonymous mutations give the estimate `(3 + 2 - 1) / 2 = 2`.
example : rateEstimate 2 1 3 = 2 := by
  norm_num [rateEstimate]

-- At `n + α = 1` the formula gives `0`, and below it the estimate is the boundary value `0`.
example : rateEstimate 1 1 0 = 0 := by
  norm_num [rateEstimate]

example : rateEstimate (1 / 2) 1 0 = 0 := by
  norm_num [rateEstimate]

-- The joint likelihood vanishes at a negative expected count, where the gamma density does.
example (α β : ℝ) (n : ℕ) : jointLik α β n (-1) = 0 := by
  simp [jointLik, ProbabilityTheory.gammaPDFReal]

-- With one class of relative rate `1` and three synonymous sites, the estimate `2` corresponds to
-- the density `2 / 3`.
example : densityEstimate (fun _ : Unit => 1) (fun _ => 3) 2 1 3 = 2 / 3 := by
  norm_num [densityEstimate, rateEstimate]

end DomainsTest.Biology.CancerGenomics.DNdScvShrinkage
