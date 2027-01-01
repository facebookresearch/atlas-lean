/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness

/-! # The upper-tree support and equal-richness likelihoods -/

open MeasureTheory WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

example (x c a : ℝ) : ¬ ValidUpperTree (n := 3) x c (fun _ => a) := by
  rintro ⟨_, r, h⟩
  exact (lt_irrefl a) (h (show (0 : Fin (3 - 1)) < 1 by decide))

-- The allocations (1, 3) and (2, 2) have the same law, not just the same total mass.
example {k : ℕ} (S : Skyline k) (x c : ℝ) (hs : ValidSkyline S x) (hc : 0 < c) (ht : c < x) :
    cladeLaw S x c 2 ![1, 3] = cladeLaw S x c 2 ![2, 2] := by
  obtain ⟨_, _, _, h⟩ := higherLevelPhylogeny_likelihood_richness S x c hs hc ht
  obtain ⟨_, f, _, _, _, _, hf, _, he⟩ := h 2 (by decide)
  rw [(hf _).2.2, (hf _).2.2]
  congr 1
  funext t
  rw [he t ![1, 3] ![2, 2] (by decide) (by decide) (by decide)]
