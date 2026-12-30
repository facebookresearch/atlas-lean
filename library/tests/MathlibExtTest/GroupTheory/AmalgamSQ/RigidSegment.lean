/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.RigidSegment

/-! # A rigid chord obtained after extension gives an actual line -/

open MathlibExt.GroupTheory.AmalgamSQ MulAction Subgroup

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V}
    {o : V} {q : G} {P : Set G}

example (e : T.Isometric G) (hfin : Finite (stabilizer G o))
    (mul : ∀ ⦃a b⦄, a ∈ P → b ∈ P → a * b ∈ P)
    (pos : ∀ ⦃a⦄, a ∈ P → 0 < T.dist o (a • o))
    (straight : ∀ ⦃a b⦄, a ∈ P → b ∈ P → T.On o (a • o) ((a * b) • o))
    (hn : ∀ K : Subgroup G, K ≤ stabilizer G o → P ⊆ ↑(normalizer (K : Set G)) → K = ⊥)
    (hq : q ∈ P) : ∃ p ∈ P, ∃ L, ∃ M : Model T G L, M.move = p * q := by
  obtain ⟨p, hp, h⟩ := rigid_extension e hfin mul pos straight hn hq
  obtain ⟨M, hm, _⟩ := h.model
  exact ⟨p, hp, _, M, hm⟩
