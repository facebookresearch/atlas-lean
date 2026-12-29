/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Centralizers
import MathlibExt.GroupTheory.CentralizerBlocks.Seed

/-!
# Tests for joins of centralizers
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

-- In one block, a comparable pair has the larger centralizer as its join.
example {G : Type} [Group G] {M : Subgroup G} (h : Block M) :
    ∃ X : Set G, Z M ⊔ M = Subgroup.centralizer X := by
  rw [sup_eq_right.mpr (show Z M ≤ M from inf_le_left)]
  exact h.centralizers.1

-- An empty defining set is allowed even when the other centralizer is arbitrary.
example {G : Type} [Group G] (h : Scheduled G) (X : Set G) :
    ∃ Y : Set G, Subgroup.centralizer X ⊔ Subgroup.centralizer ∅ = Subgroup.centralizer Y :=
  h.join ⟨X, rfl⟩ ⟨∅, rfl⟩

example : ∃ (G : Type) (_ : Group G) (X Y : Set G),
    Subgroup.centralizer X ⊔ Subgroup.centralizer Y = ⊤ ∧
    Subgroup.centralizer X ≠ ⊤ ∧ Subgroup.centralizer Y ≠ ⊤ := by
  obtain ⟨G, g, h, M, N, hm, hn, hd, _⟩ := exists_pair
  refine ⟨G, g, M, N, ?_⟩
  rw [← hm.centralizers.2, ← hn.centralizers.2]
  have proper {A B : Subgroup G} (ha : Block A) (hb : Block B) (hne : A ≠ B) : Z A ≠ ⊤ := by
    intro e
    obtain ⟨c, hc, hc1⟩ := hb.center
    exact hne (ha.unique hb ((show Z A ≤ A from inf_le_left) (e.symm.le (Subgroup.mem_top c)))
      (mem_Z.mp hc).1 hc1)
  exact ⟨h.generate hm hn hd, proper hm hn hd, proper hn hm hd.symm⟩

end MathlibExt.GroupTheory.CentralizerBlocks
