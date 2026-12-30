/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TreeActionFixedPoint
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Data.Fintype.Perm

/-!
# Actions given by a homomorphism, an exchanged edge, and finite orbits
-/

open SimpleGraph CerednikDrinfeld.Mumford

example {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {G : Type*} [Group G] [Finite G]
    (ρ : G →* (T ≃g T)) :
    (∃ v, ∀ g, ρ g v = v) ∨ ∃ e ∈ T.edgeSet, ∀ g, Sym2.map (ρ g) e = e := by
  let : MulAction G V := MulAction.compHom V ρ
  have : GraphAction G T := ⟨fun g _ _ => (ρ g).map_adj_iff.mpr⟩
  rcases hT.exists_fixed_vertex_or_edge_of_finite (G := G) with h | ⟨v, w, hvw, h⟩
  · exact .inl h
  · exact .inr ⟨s(v, w), hvw, h⟩

example {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {G : Type*} [Group G] [MulAction G V]
    [GraphAction G T] {v₀ : V} (hf : (MulAction.orbit G v₀).Finite) :
    (∃ v : V, ∀ g : G, g • v = v) ∨ ∃ v w : V, T.Adj v w ∧ ∀ g : G, s(g • v, g • w) = s(v, w) :=
  hT.exists_fixed_vertex_or_edge_of_bddAbove <| (hf.image (T.dist v₀)).bddAbove.mono <| by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, rfl⟩

/- The two ends of a single edge can be exchanged, and then no vertex is fixed. -/
example : (⊤ : SimpleGraph Bool).IsTree ∧ ¬∃ v : Bool, ∀ g : Equiv.Perm Bool, g • v = v := by
  refine ⟨isTree_iff_connected_and_card.mpr ⟨connected_top, ?_⟩, by decide⟩
  simp [Nat.card_eq_fintype_card]
  rfl
