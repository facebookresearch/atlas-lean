/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeBridgeAugmentation
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic

/-! Exact odd-star and double-star examples, and the two small-order boundary cases. -/

namespace SimpleGraph.TreeAugmentation.Tests

open Finset

local notation "leaves" =>
  (fun (T : SimpleGraph _) => Set.ofPred (fun x => ExistsUnique (SimpleGraph.Adj T x)))

private abbrev star := starGraph (0 : Fin 4)
private def links : Finset (Sym2 (Fin 4)) := {s(1,2),s(2,3)}
private abbrev H := augmented star links

private abbrev starEdge (x y : Fin 4) : Prop := x ≠ y ∧ (x = 0 ∨ y = 0)
private instance (x y : Fin 4) : Decidable (H.Adj x y) :=
  decidable_of_iff (starEdge x y ∨ (s(x,y) ∈ links ∧ x ≠ y)) (by
    change _ ↔ star.Adj x y ∨ (fromEdgeSet (links : Set _)).Adj x y
    rw [starGraph_adj,fromEdgeSet_adj]; rfl)

private theorem leaves3 : (leaves star).ncard = 3 := by
  have eq : leaves star = (↑({1,2,3} : Finset (Fin 4)) : Set _) := by
    ext v; change (∃! w, star.Adj v w) ↔ _
    simp only [starGraph_adj, ExistsUnique, Finset.mem_coe]; fin_cases v <;> decide
  rw [eq,Set.ncard_coe_finset]; decide

-- Some leaf must be repeated; these links repeat vertex 2. They create two triangles,
-- so each edge has a detour of length two avoiding it.
example : IsAugmentation star links ∧ links.card = 2 ∧
    ∀ F, IsAugmentation star F → 2 ≤ F.card := by
  have triangles : ∀ u v, H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj w v := by decide
  have robust : H.IsEdgeConnected 2 := by
    rw [augmented_two_iff_bridgeless (isTree_starGraph _)]
    refine Sym2.ind fun u v uv => ?_
    obtain ⟨w,uw,wv⟩ := triangles _ _ uv
    rw [isBridge_iff,not_not]
    apply (show (H.deleteEdges {s(u,v)}).Adj u w from deleteEdges_adj.mpr ⟨uw,?_⟩).reachable.trans
      (show (H.deleteEdges {s(u,v)}).Adj w v from deleteEdges_adj.mpr ⟨wv,?_⟩).reachable
    · intro eq; rcases Sym2.eq_iff.mp eq with h | h
      · exact wv.ne h.2
      · exact uw.ne.symm h.2
    · intro eq; rcases Sym2.eq_iff.mp eq with h | h
      · exact uw.ne.symm h.1
      · exact wv.ne h.1
  refine ⟨⟨?_,robust⟩,by decide,?_⟩
  · intro e he; rcases mem_insert.mp he with rfl | he
    · exact ⟨by decide,by rw [star.mem_edgeSet,starGraph_adj]; decide⟩
    · obtain rfl := mem_singleton.mp he
      exact ⟨by decide,by rw [star.mem_edgeSet,starGraph_adj]; decide⟩
  · intro F ok; have h := leaves_le_twice_card ok; rw [leaves3] at h; omega

private def old : Finset (Sym2 (Fin 6)) := {s(0,1),s(0,2),s(0,3),s(3,4),s(3,5)}
private abbrev doubleStar : SimpleGraph (Fin 6) := fromEdgeSet (old : Set _)
private def wrong : Finset (Sym2 (Fin 6)) := {s(1,2),s(4,5)}
private instance (x y : Fin 6) : Decidable (doubleStar.Adj x y) :=
  decidable_of_iff (s(x,y) ∈ old ∧ x ≠ y) (fromEdgeSet_adj _).symm

private theorem tree : doubleStar.IsTree := by
  rw [isTree_iff_connected_and_card]
  have center : doubleStar.Adj 0 3 := by decide
  have route (v : Fin 6) : doubleStar.Reachable 0 v := by
    rcases (by decide : ∀ v : Fin 6, v = 0 ∨ doubleStar.Adj 0 v ∨ doubleStar.Adj 3 v) v with
      h | h | h
    · subst v; exact .rfl
    · exact h.reachable
    · exact center.reachable.trans h.reachable
  refine ⟨⟨fun x y => (route x).symm.trans (route y)⟩,?_⟩
  have valid : ∀ e ∈ old, ¬ e.IsDiag := by decide
  have eq : doubleStar.edgeSet = (old : Set _) := by
    rw [edgeSet_fromEdgeSet]; ext e; exact ⟨fun h => h.1, fun h => ⟨h,valid _ h⟩⟩
  rw [Nat.card_coe_set_eq,eq,Set.ncard_coe_finset,Nat.card_fin]; decide

-- All four leaves receive incidences, but pairing within each half leaves 0--3 a bridge.
example : doubleStar.IsTree ∧ wrong.card = 2 ∧
    IsLeast {n | ∃ F, IsAugmentation doubleStar F ∧ F.card = n} 2 ∧
    (∀ v ∈ leaves doubleStar, ∃ e ∈ wrong, v ∈ e) ∧ ¬IsAugmentation doubleStar wrong := by
  have leafEq : leaves doubleStar = (↑({1,2,4,5} : Finset (Fin 6)) : Set _) := by
    ext v; change (∃! w, doubleStar.Adj v w) ↔ _
    simp only [ExistsUnique, Finset.mem_coe]; fin_cases v <;> decide
  have h := isLeast_augmentation_card tree (by simp : 3 ≤ Nat.card (Fin 6))
  rw [leafEq,Set.ncard_coe_finset] at h
  refine ⟨tree, by decide, h, ?_, ?_⟩
  · rw [leafEq]; decide
  · intro ok
    obtain ⟨x,y,mem,separated⟩ := (isAugmentation_iff_covers tree ok.1).mp ok 0 3 (by decide)
    have routes : ∀ x y : Fin 6, s(x,y) ∈ wrong →
        ∃ z, doubleStar.Adj x z ∧ s(x,z) ≠ s(0,3) ∧ doubleStar.Adj z y ∧ s(z,y) ≠ s(0,3) := by
      decide
    obtain ⟨z,xz,p,zy,q⟩ := routes x y mem
    exact separated ((show (doubleStar.deleteEdges {s(0,3)}).Adj x z from
      deleteEdges_adj.mpr ⟨xz,p⟩).reachable.trans (deleteEdges_adj.mpr ⟨zy,q⟩).reachable)

example : ¬ ∃ F, IsAugmentation (⊤ : SimpleGraph (Fin 2)) F := by
  rintro ⟨F,ok⟩
  have empty : F = ∅ := eq_empty_iff_forall_notMem.mpr <| Sym2.ind fun x y h => by
    obtain ⟨nonloop,missing⟩ := ok.1 _ h
    exact missing (show x ≠ y from fun eq => nonloop (Sym2.mk_isDiag_iff.mpr eq))
  have lower := leaves_le_twice_card ok; rw [empty] at lower
  have eq : leaves (⊤ : SimpleGraph (Fin 2)) = Set.univ := Set.eq_univ_of_forall
    (by unfold ExistsUnique; decide : ∀ x : Fin 2, ∃! y : Fin 2, x ≠ y)
  simp [eq] at lower

example : IsAugmentation (⊥ : SimpleGraph (Fin 1)) ∅ :=
  ⟨fun _ h => (notMem_empty _ h).elim, IsEdgeConnected.of_subsingleton⟩

-- An optimum need not consist only of leaf-to-leaf links. The two triangles share
-- vertex 0. Removing {1,2} and {0,4} leaves a tree with leaves 1, 2 and 4.
private def baseFive : Finset (Sym2 (Fin 5)) := {s(0,1), s(0,2), s(0,3), s(3,4)}
private abbrev five : SimpleGraph (Fin 5) := fromEdgeSet (baseFive : Set _)
private def extraFive : Finset (Sym2 (Fin 5)) := {s(1,2), s(0,4)}
private instance (x y : Fin 5) : Decidable (five.Adj x y) :=
  decidable_of_iff (s(x,y) ∈ baseFive ∧ x ≠ y) (fromEdgeSet_adj _).symm
private instance (x y : Fin 5) : Decidable ((augmented five extraFive).Adj x y) :=
  decidable_of_iff (five.Adj x y ∨ (s(x,y) ∈ extraFive ∧ x ≠ y)) (by
    change _ ↔ five.Adj x y ∨ (fromEdgeSet (extraFive : Set _)).Adj x y
    simp only [fromEdgeSet_adj, Finset.mem_coe])
example : five.IsTree ∧ IsAugmentation five extraFive ∧
    (∃ e ∈ extraFive, ∃ x ∈ e, x ∉ leaves five) ∧
    IsLeast {n | ∃ F, IsAugmentation five F ∧ F.card = n} extraFive.card := by
  have legal : ∀ e ∈ extraFive, ¬e.IsDiag ∧ e ∉ five.edgeSet := by
    simpa [five, edgeSet_fromEdgeSet] using
      (by decide : ∀ e ∈ extraFive, ¬e.IsDiag ∧ ¬(e ∈ baseFive ∧ ¬e.IsDiag))
  have robust : (augmented five extraFive).IsEdgeConnected 2 := by
    rw [isEdgeConnected_two_iff_forall_preconnected]
    decide +kernel
  have ok : IsAugmentation five extraFive := ⟨legal, robust⟩
  have three : leaves five = (↑({1,2,4} : Finset (Fin 5)) : Set _) := by
    ext v; change (∃! w, five.Adj v w) ↔ _
    simp only [ExistsUnique, Finset.mem_coe]; fin_cases v <;> decide
  have isTree : five.IsTree := by
    rw [isTree_iff_connected_and_card]
    have edges : five.edgeSet = (baseFive : Set _) := by
      rw [edgeSet_fromEdgeSet]; ext e
      exact ⟨fun h => h.1, fun h => ⟨h, (by decide : ∀ e ∈ baseFive, ¬e.IsDiag) e h⟩⟩
    rw [Nat.card_coe_set_eq, edges, Set.ncard_coe_finset, Nat.card_fin]; decide +kernel
  refine ⟨isTree, ok, ⟨s(0,4), by decide, 0, Sym2.mem_mk_left .., ?_⟩, ⟨⟨_, ok, rfl⟩, ?_⟩⟩
  · rw [three]; decide
  · rintro n ⟨F, hf, rfl⟩
    have lower := leaves_le_twice_card hf
    rw [three, Set.ncard_coe_finset] at lower
    have size : extraFive.card = 2 := by decide
    have card : ({1,2,4} : Finset (Fin 5)).card = 3 := by decide
    omega

end SimpleGraph.TreeAugmentation.Tests
