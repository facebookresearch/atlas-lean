/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Cut

/-! # Cut endpoints and impossible sizes -/

open MeasureTheory WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

example (a b : ℝ) (hab : a < b) : cutTree a [a, b, a, a] = ([b], [2, 3]) := by
  simp [cutTree, hab]

example {k : ℕ} (S : Skyline k) (x c : ℝ) (hs : ValidSkyline S x) (hc : 0 < c) (ht : c < x) :
    cladeLaw S x c 1 (fun _ => 0) Set.univ = 0 := by
  simpa [factor] using (cut_rect hs hc ht (n := 1) le_rfl (fun _ => Set.univ)
    (fun _ => MeasurableSet.univ)).2 (fun _ => 0)
