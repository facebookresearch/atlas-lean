/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.BlockPartialSums

open Filter Topology Finset Real
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

-- The smallest positive block size is allowed.
example : OrderedHasSum (fun _ : ℕ => (0 : ℝ)) 0 := by
  apply orderedHasSum_of_fixed_block_limit (m := 1) (by decide) tendsto_const_nhds
  simp

-- Sampling every third sum gives the very same limit for the full series.
example {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : Tendsto (fun n => ∑ i ∈ range (3 * n), f i) atTop (𝓝 2)) : OrderedHasSum f 2 :=
  orderedHasSum_of_fixed_block_limit (by decide : 0 < 3) hf h

-- Even sums alone do not suffice, even when their limit is zero.
example : ∃ f : ℕ → ℝ, Tendsto (fun n => ∑ i ∈ range (2 * n), f i) atTop (𝓝 0) ∧
    (¬ Tendsto f atTop (𝓝 0)) ∧ ¬ OrderedHasSum f 0 := by
  obtain ⟨f, h₂, hn, hd⟩ := exists_even_partial_limit_not_null_terms
  exact ⟨f, h₂, hn, fun h => hd ⟨0, h⟩⟩

-- In the null-term counterexample, a subsequence tends to zero, but no fixed positive
-- block sampling can tend to zero (it would force convergence of the full series).
example : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ∑ i ∈ range (φ n), f i) atTop (𝓝 0)) ∧
    ∀ m : ℕ, 0 < m → ¬ Tendsto (fun n => ∑ i ∈ range (m * n), f i) atTop (𝓝 0) := by
  obtain ⟨f, hf, hs, hd⟩ := exists_null_terms_subsequence_partial_limit_not_convergent
  exact ⟨f, hf, hs, fun m hm h => hd ⟨0, orderedHasSum_of_fixed_block_limit hm hf h⟩⟩
