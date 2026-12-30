/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ErdosProblem1036ErdosHajnalHolds

/-!
# Tests for the Erdős–Hajnal bound
-/

open Filter MathlibExt.GraphTheory.ErdosProblem1036Wanted

-- A single positive exponent works simultaneously for the graph and its complement.
example : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    NoLargeBiclique G (12 * Real.log n) →
    ∀ H ∈ ({G, Gᶜ} : Set (SimpleGraph (Fin n))), ∃ S : Set (Set (Fin n)),
      (2 : ℝ) ^ (δ * n) ≤ S.ncard ∧
      ∀ s ∈ S, ∀ t ∈ S, (H.induce s ≃g H.induce t) → s = t := by
  obtain ⟨δ, hδ, h⟩ := erdosHajnal_holds 12 (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn G hg H hh
  have bound : NoLargeBiclique H (12 * Real.log n) := by
    rcases Set.mem_insert_iff.mp hh with rfl | hEq
    · exact hg
    rw [Set.mem_singleton_iff.mp hEq]
    intro k hk
    rw [compl_compl] at hk
    exact hg k hk.symm
  obtain ⟨S, pair, size⟩ := hn H bound
  refine ⟨S, size, fun s hs t ht e => Classical.byContradiction fun ne => (pair hs ht ne).false e⟩
