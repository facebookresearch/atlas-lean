/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Relations

/-! # Images of both letters in one common quotient -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {L : ℤ}
    {D : Model T G L} {t u : G} {H : Subgroup G}

example (hm : D.move ∈ H) (ht : t ∈ H) (hb : D.Break t) (hu : u ∈ H)
    (z : Bool → G) (hz : ∀ e, D.Break (u * z e)) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ e, ∃ a ∈ H, (↑a : G ⧸ N) = ↑(z e) := by
  obtain ⟨N, hn, _, h⟩ := Model.relations hm ht hb hu z hz
  refine ⟨N, hn, fun e => ?_⟩
  obtain ⟨a, ha, he⟩ := h e
  exact ⟨a⁻¹, H.inv_mem ha, by rwa [QuotientGroup.eq, inv_inv]⟩
