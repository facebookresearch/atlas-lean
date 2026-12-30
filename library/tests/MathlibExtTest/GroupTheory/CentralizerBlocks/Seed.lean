/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Seed

/-!
# A nonabelian block and another block
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

-- The proper block gives a second block with a different center.
example : ∃ (G : Type) (_ : Group G) (M N : Subgroup G),
    Block M ∧ Block N ∧ Z M ≠ M ∧ Z M ≠ Z N := by
  obtain ⟨G, g, _, M, N, hm, hn, hd, hneq⟩ := exists_pair
  refine ⟨G, g, M, N, hm, hn, hneq, ?_⟩
  intro e
  obtain ⟨a, ha, hne⟩ := hm.center
  have he := hm.unique hn (mem_Z.mp ha).1 (mem_Z.mp (e ▸ ha : a ∈ Z N)).1 hne
  exact hd he

end MathlibExt.GroupTheory.CentralizerBlocks
