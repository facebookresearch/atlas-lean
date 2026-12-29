/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Directions

/-!
# Tests for directions and markers
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Directions

variable {G : Type} [Group G] {B : Subgroup G}

example (B : Subgroup G) : dir B (-20) ≠ dir B 20 :=
  (dir_inj B).ne (by decide)

example (F : Letters B) (hB : Block B) : marker F (-2) ≠ 1 := by
  obtain ⟨s, _⟩ := active F hB ⊥ (-2) (by decide) (by decide)
  exact fun e ↦ s.moves (by rw [e, one_smul])

-- A path with an unrestricted inner turn can still use code zero.
example (F : Letters B) (hB : Block B) {A : Subgroup (Stage B)} (hA : Near B A)
    (a : Stage B) (ha : a ∈ A) (hn : a ≠ 1) :
    ∃ s : Trace.Segment (geometry F hB) A a 0 0, 2 ≤ s.n := by
  obtain ⟨s⟩ := short F hB hA A ha hn
  exact ⟨s, s.size⟩

end MathlibExt.GroupTheory.CentralizerBlocks.Directions
