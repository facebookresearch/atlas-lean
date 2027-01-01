/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Marks

open Real MeasureTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (ν : ℝ) (n : ℕ) (w : Noise) :
    arrival ν n (w []).2.2 = mutationAge ν w [] n := rfl

example : (∫ v, exp (-(2 * arrival 1 1 v)) ∂gapLaw) = (1 / 3 : ℝ) ^ 2 := by
  rw [arrival_transform one_pos (by norm_num)]
  norm_num
