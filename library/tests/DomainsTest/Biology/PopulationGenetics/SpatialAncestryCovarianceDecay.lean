/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.SpatialAncestryCovarianceDecay
import Domains.Biology.PopulationGenetics.SpatialAncestryRandomGrid
import Mathlib.Tactic.NormNum

open SpatialAncestry ProbabilityTheory

-- With one heterozygous individual at one locus the bias-corrected estimate can be negative.
example : originEstimate (n := 1) (p := 1) (fun _ _ ↦ 1) = -1/4 := by
  norm_num [originEstimate, alleleMean, halfDose, factorialDose, Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_one]

-- Half a cell away in the negative horizontal direction has half the zero-lag covariance.
example : cov[gridFrequency 0, gridFrequency (-(1/2),0); gridLaw] = 1/32 := by
  rw [(stationaryGridMoments _ _).2]; norm_num

-- At a full grid step the points have independent cell labels, hence covariance zero.
example : cov[gridFrequency (3,4), gridFrequency (4,5); gridLaw] = 0 := by
  rw [(stationaryGridMoments _ _).2]; norm_num
