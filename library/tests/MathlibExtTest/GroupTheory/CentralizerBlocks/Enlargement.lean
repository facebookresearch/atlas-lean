/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Enlargement

/-!
# Tests for preserving centers
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Directions

variable {G : Type} [Group G] {A B : Subgroup G}

example (B : Subgroup G) : z B ∈ Z (aux B).range :=
  (carries_prod B (incl B) (aux B) (glue B)).2

-- Distinct conjugates are allowed in the near-block construction.
example (h : Block B) (r : G) (hr : r ∉ B) :
    ∃ N : Subgroup (Stage B), Block N ∧ Near B N ∧
      Carries (incl B) (B.map (MulAut.conj r).toMonoidHom) N := by
  apply prepare (h.conj r) h
  intro e
  obtain ⟨a, ha, hn⟩ := h.center
  exact hr (h.mal r a hn (mem_Z.mp ha).1
    (e ▸ (show r * a * r⁻¹ ∈ B.map (MulAut.conj r).toMonoidHom from ⟨a, (mem_Z.mp ha).1, rfl⟩)))

end MathlibExt.GroupTheory.CentralizerBlocks.Directions
