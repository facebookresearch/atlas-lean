/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Connectors

/-!
# A repeated letter preserves the rank of its image
-/

open MathlibExt.GroupTheory.LinearGroupFreePair

example {K G : Type} [NormedField K] [Group G] {n : ℕ} {ρ : G →* Mat n K}
    (h : Separates ρ) (hp : ∃ A B, AnnihilatingPair ρ A B) :
    ∃ L : Letter → Mat n K, SignedLimits ρ L ∧ ∀ i, (L i * L i).rank = (L i).rank := by
  obtain ⟨L, hl, _, _, hr⟩ := h.signed_limits hp
  have hn : ∀ i : Letter, i ≠ opposite i := by decide
  exact ⟨L, hl, fun i ↦ hr i i (hn i)⟩
