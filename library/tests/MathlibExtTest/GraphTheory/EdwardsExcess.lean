/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.EdwardsExcess
import Mathlib.Tactic.Linarith

/-!
# Testing unbounded excess over Edwards' bound

The edge count can also be required to exceed any prescribed threshold. Testing the
conclusion on a star rules out a vacuous witness, including the case `m = 0`.
-/

open SimpleGraph
open MathlibExt.GraphTheory.BipartiteSubgraphEdwardsExcessErdosProblem127Wanted

example (K : ℝ) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.edgeSet.ncard = m →
      ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
        (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + K ≤ H.edgeSet.ncard := by
  obtain ⟨m, hm⟩ := edwardsExcessUnbounded_holds (max K (N + 1))
  refine ⟨m, ?_, ?_⟩
  · let G := completeBipartiteGraph Unit (Fin m)
    have hG : G.edgeSet.ncard = m := by
      simp [G, Set.ncard, encard_edgeSet_completeBipartiteGraph]
    obtain ⟨H, hle, _, hcut⟩ := hm _ G hG
    have hcard : (H.edgeSet.ncard : ℝ) ≤ m := by
      exact_mod_cast (Set.ncard_le_ncard (edgeSet_mono hle)).trans_eq hG
    have : (N : ℝ) < m := by
      linarith [le_max_right K ((N : ℝ) + 1), Real.sqrt_nonneg (8 * (m : ℝ) + 1),
        Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast this
  · intro V _ G hG
    obtain ⟨H, hle, hbi, hcut⟩ := hm V G hG
    exact ⟨H, hle, hbi, (add_le_add_right (le_max_left _ _) _).trans hcut⟩
