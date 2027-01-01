/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Rates

/-! # Present-time parameters and right-continuous rates -/

open WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

example {k : ℕ} (S : Skyline k) : S.pZero 0 = 0 ∧ S.ratio 0 = 0 ∧ S.tip 0 = 1 := by
  simp [Skyline.tip, Skyline.pZero, Skyline.ratio, Skyline.growth, Skyline.scale]

example (S : Skyline 1) (t : ℝ) (ht : S.times 1 = t) : rateAt S S.birth t = S.birth 1 := by
  simp [rateAt, ht]

example {k : ℕ} (S : Skyline k) (x t : ℝ) (hs : ValidSkyline S x) (ht : 0 ≤ t)
    (hr : ∀ s ∈ Set.Ico 0 t, rateAt S S.birth s = 1 ∧ rateAt S S.death s = 0) :
    S.pZero t = 0 := by
  simpa using (Skyline.constant_rates hs ht 1 0 hr one_ne_zero).1
