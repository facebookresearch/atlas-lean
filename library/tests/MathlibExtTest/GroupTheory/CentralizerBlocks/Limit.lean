/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Limit

/-!
# Tests for limit blocks
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {G : Type} [Group G] (h : Scheduled G) {u v : G}

include h in
-- A common nonidentity commuter puts both elements in one block.
example {a : G} (ha : a ≠ 1) (hu : a * u = u * a) (hv : a * v = v * a) :
    ∃ M : Subgroup G, Block M ∧ u ∈ M ∧ v ∈ M := by
  obtain ⟨M, hm, hx⟩ := h.cover ha
  exact ⟨M, hm, hm.mal.comm hx ha hu, hm.mal.comm hx ha hv⟩

include h in
example (hu : u ≠ 1) (hv : v ≠ 1)
    (hc : ∀ a : G, u * a = a * u → v * a = a * v → a = 1) :
    ∃ M N : Subgroup G, u ∈ M ∧ v ∈ N ∧ Z M ⊔ Z N = ⊤ := by
  obtain ⟨M, hm, hx⟩ := h.cover hu
  obtain ⟨N, hn, hy⟩ := h.cover hv
  refine ⟨M, N, hx, hy, h.generate hm hn ?_⟩
  rintro rfl
  obtain ⟨a, ha, hne⟩ := hm.center
  exact hne (hc a ((mem_Z.mp ha).2 u hx) ((mem_Z.mp ha).2 v hy))

end MathlibExt.GroupTheory.CentralizerBlocks
