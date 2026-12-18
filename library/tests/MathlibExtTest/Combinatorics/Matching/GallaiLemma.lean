/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.GallaiLemma
import Mathlib.SetTheory.Cardinal.NatCard

open SimpleGraph MathlibExt.Combinatorics.Matching MathlibExt.Combinatorics.Matching.GallaiEdmonds

private theorem small_matching {V : Type*} [Finite V] (G : SimpleGraph V)
    (hc : Nat.card V ≤ 3) {a b : V} (he : G.Adj a b) : matchingNum G = 1 := by
  obtain ⟨M, hm⟩ := exists_maximum_matching G
  have hb := matching_exposed_add G hm.1
  rw [hm.ncard_eq_matchingNum] at hb
  have hl := ncard_le_matchingNum (Subgraph.IsMatching.subgraphOfAdj he)
  rw [edgeSet_subgraphOfAdj, Set.ncard_singleton] at hl
  omega

-- In the triangle the matching number stays one after every deletion, not just after some deletion.
example : IsFactorCritical (⊤ : SimpleGraph (Fin 3)) := by
  apply (factorCritical_of_matchingNum_delete_eq _ connected_top ?_).1
  intro v
  have hV : Nat.card ↥(({v} : Set (Fin 3))ᶜ) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  have : Nontrivial ↥(({v} : Set (Fin 3))ᶜ) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne ↥(({v} : Set (Fin 3))ᶜ)
  have he : ((⊤ : SimpleGraph (Fin 3)).induce {v}ᶜ).Adj a b := fun h ↦ hab (Subtype.ext h)
  rw [small_matching _ (by omega) he,
    small_matching _ (by simp) (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)]

-- In contrast, a connected graph on an even number of vertices cannot pass the deletion test.
example {V : Type*} [Finite V] (G : SimpleGraph V) (hc : G.Connected) (he : Even (Nat.card V)) :
    ¬∀ v : V, matchingNum (G.induce {v}ᶜ) = matchingNum G :=
  fun h ↦ (Nat.not_odd_iff_even.mpr he) (factorCritical_of_matchingNum_delete_eq G hc h).2.1
