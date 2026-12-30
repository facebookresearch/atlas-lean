/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Survival

open Domains.Biology.CancerGenomics.ExponentialPopulationSFS
open Domains.Biology.CancerGenomics.PopulationSpectrumLimits
open Filter

example (a r : ℝ) (w : Noise) (h : offspring w [] = 0) : ¬ Survives a w := by
  apply not_survives_of_dies (r := r)
  change ∀ᶠ n in atTop, weight a r n w = 0
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n => simp [weight_succ, h]
