/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Constants

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (j : ℕ) :
    coefficient 1 2 (marked one_pos one_pos u {j}).profile =
      sfsConstant 2 (sizeProb 1 u) j := by
  rw [coefficient_marked one_pos one_pos (by norm_num), one_mul]
  simp only [sizeIntegral, sizeEvent, sfsConstant, sizeProb, neg_mul, Set.mem_singleton_iff]
