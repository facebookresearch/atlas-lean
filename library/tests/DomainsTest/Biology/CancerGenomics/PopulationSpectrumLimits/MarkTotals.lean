/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.MarkTotals

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits

example (u : PMF ℕ) (ω : Noise) (hf : (prior 1 1 ω).Finite) (t : ℝ) :
    (marked one_pos one_pos u Set.univ).value t ω = mutationCount 1 1 ω t [] := by
  simp [marked_value one_pos one_pos u Set.univ hf]

example (u : PMF ℕ) (ω : Noise) (H : Set ℕ) :
    (marked one_pos one_pos u H).value (-2) ω = 0 :=
  (marked one_pos one_pos u H).before _ (by norm_num) _
