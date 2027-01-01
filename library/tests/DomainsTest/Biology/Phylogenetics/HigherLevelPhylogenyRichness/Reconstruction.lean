/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HigherLevelPhylogenyRichness.Reconstruction

/-! # Termination at the present and suppression of unary births -/

open WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

example {k : ℕ} (S : Skyline k) (u : SkylineNoise) : reconstructedTree S 0 u = some [] := by
  have hn : nextEventAge S 0 (u (0, 0)) = none := by
    have h := Real.log_nonpos (u (0, 0)).2.1 (u (0, 0)).2.2
    simp [nextEventAge, eventHazard, not_lt.mpr (neg_nonneg.mpr h)]
  have ht (d : ℕ) : truncatedTree S u (d + 1) 0 0 = some [] := by simp [truncatedTree, hn]
  have he : ∃ tree, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedTree S u d 0 0 = tree := by
    refine ⟨some [], 1, ?_⟩
    rintro (_ | d) hd
    · omega
    · exact ht d
  rw [reconstructedTree, dite_eq_left he]
  obtain ⟨n, h⟩ := he.choose_spec
  exact (h (n + 1) (by omega)).symm.trans (ht n)

example (s : ℝ) (l : List ℝ) :
    pruneBirth s (some l) none = some l ∧ pruneBirth s none (some l) = some l := ⟨rfl, rfl⟩
