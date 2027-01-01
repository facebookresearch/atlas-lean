/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Blocks

/-!
# Tests for block uniqueness
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {G : Type} [Group G]

-- A block meeting the center off the identity contains the whole group.
example {M : Subgroup G} (h : Block M) (a : G) (ha : a ∈ M) (hn : a ≠ 1)
    (hc : ∀ g : G, a * g = g * a) : M = ⊤ :=
  top_unique fun g _ ↦ h.mal.comm ha hn (hc g)

-- A block and its conjugate cannot overlap nontrivially unless they coincide.
example {M : Subgroup G} (h : Block M) (g x : G) (hx : x ∈ M)
    (hne : x ≠ 1) (hg : g * x * g⁻¹ ∈ M) : M = M.map (MulAut.conj g).toMonoidHom :=
  h.unique (h.conj g) hg ⟨x, hx, rfl⟩ (by
    intro e
    apply hne
    exact (MulAut.conj g).injective (e.trans (map_one (MulAut.conj g)).symm))

end MathlibExt.GroupTheory.CentralizerBlocks
