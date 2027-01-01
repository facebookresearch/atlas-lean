/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HosoyaIndexTreeExtremality
import Mathlib.Tactic.FinCases

namespace MathlibExtTest.Combinatorics.SimpleGraph.HosoyaIndexTreeExtremality

private def castPath {m n : ℕ} (h : m = n) :
    SimpleGraph.pathGraph m ≃g SimpleGraph.pathGraph n :=
  h ▸ SimpleGraph.Iso.refl

/-!
# Tests for Hosoya's $Z$-index tree extremality theorem
-/

example : (SimpleGraph.pathGraph 0).hosoyaIndex = 1 := by
  simpa using SimpleGraph.hosoyaIndex_pathGraph 0

example : (SimpleGraph.starGraph (0 : Fin 1)).hosoyaIndex = 1 := by
  simpa using SimpleGraph.hosoyaIndex_starGraph (0 : Fin 1)

example : (SimpleGraph.pathGraph 4).hosoyaIndex = 5 :=
  (SimpleGraph.hosoyaIndex_pathGraph 4).trans (by decide)

example : (SimpleGraph.starGraph (2 : Fin 5)).hosoyaIndex = 5 := by
  simpa using SimpleGraph.hosoyaIndex_starGraph (2 : Fin 5)

example : (SimpleGraph.pathGraph 5).hosoyaIndex = 8 :=
  (SimpleGraph.hosoyaIndex_pathGraph 5).trans (by decide)

-- Verify the `n = 1` tree extremality bounds and equalities.
example :
    let T : SimpleGraph (Fin 1) := ⊥
    T.hosoyaIndex = 1 ∧
      (∃ c : Fin 1, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
      Nonempty (T ≃g SimpleGraph.pathGraph 1) := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ by fin_cases a; fin_cases b; exact .refl 0⟩, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    simp
  have h := (SimpleGraph.extremal_hosoyaIndex_of_isTree (⊥ : SimpleGraph (Fin 1)) hT).2.2.2.2
    (by decide)
  exact ⟨h.2.2.1, h.1, h.2.1⟩

-- Separate `n = 2` tree case on a non-`Fin` finite type (`Bool`).
example :
    let T : SimpleGraph Bool := ⊤
    (∃ c : Bool, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
      Nonempty (T ≃g SimpleGraph.pathGraph 2) ∧
      T.hosoyaIndex = 2 ∧ T.hosoyaIndex = Nat.fib 3 := by
  have hT : (⊤ : SimpleGraph Bool).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ by
      by_cases hab : a = b
      · subst hab; exact .refl _
      · exact SimpleGraph.Adj.reachable hab⟩, ?_⟩
    have hcardE : (⊤ : SimpleGraph Bool).edgeFinset.card = 1 := by decide
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardE,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  simpa using
    (SimpleGraph.extremal_hosoyaIndex_of_isTree (⊤ : SimpleGraph Bool) hT).2.2.2.2 (by decide)

-- Separate `n = 3` tree case on a star centered at `2` (distinct from `pathGraph 3`).
private def vee3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)

private instance instVee3AdjDecidableRel : DecidableRel vee3.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 3 ↦
    (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)).Adj

private theorem vee3_isTree : vee3.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h2 : ∀ x : Fin 3, vee3.Reachable x 2 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact .refl 2
    exact (h2 a).trans (h2 b).symm
  · rw [← vee3.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

example :
    (∃ c : Fin 3, Nonempty (vee3 ≃g SimpleGraph.starGraph c)) ∧
      Nonempty (vee3 ≃g SimpleGraph.pathGraph 3) ∧
      vee3.hosoyaIndex = 3 ∧ vee3.hosoyaIndex = Nat.fib 4 := by
  obtain ⟨hs, ⟨e⟩, h1, h2⟩ :=
    (SimpleGraph.extremal_hosoyaIndex_of_isTree vee3 vee3_isTree).2.2.2.2 (by decide)
  have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  exact ⟨hs, ⟨e.trans (castPath hc)⟩, by simpa [hc] using h1, by simpa [hc] using h2⟩

-- Reverse direction for `n = 4` minimum: equality `hosoyaIndex = 4` yields a star witness.
private def star4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2)

private instance instStar4AdjDecidableRel : DecidableRel star4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2)).Adj

private theorem star4_isTree : star4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h2 : ∀ x : Fin 4, star4.Reachable x 2 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact .refl 2
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h2 a).trans (h2 b).symm
  · rw [← star4.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

example : ∃ c : Fin 4, Nonempty (star4 ≃g SimpleGraph.starGraph c) := by
  have h := (SimpleGraph.extremal_hosoyaIndex_of_isTree star4 star4_isTree).2.2.1 (by decide)
  have hz : star4.hosoyaIndex = 4 := by decide +kernel
  exact h.mp (by simpa using hz)

-- Reverse direction for `n = 4` maximum: equality `hosoyaIndex = F_5` yields a path witness.
private def permutedPath4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

private instance instPermutedPath4AdjDecidableRel : DecidableRel permutedPath4.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 4 ↦
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)).Adj

private theorem permutedPath4_isTree : permutedPath4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin 4, permutedPath4.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact .refl 0
      · exact ((SimpleGraph.Adj.reachable (by decide : permutedPath4.Adj 1 3)).trans
          (SimpleGraph.Adj.reachable (by decide : permutedPath4.Adj 3 2))).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : permutedPath4.Adj 3 2)).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact (h0 a).trans (h0 b).symm
  · rw [← permutedPath4.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

example : Nonempty (permutedPath4 ≃g SimpleGraph.pathGraph 4) := by
  have h :=
    (SimpleGraph.extremal_hosoyaIndex_of_isTree permutedPath4 permutedPath4_isTree).2.2.2.1
      (by decide)
  have hz : permutedPath4.hosoyaIndex = Nat.fib (4 + 1) := by decide +kernel
  have hc : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  obtain ⟨e⟩ := h.mp (by simpa [hc] using hz)
  exact ⟨e.trans (castPath hc)⟩

-- On `n = 4`, the star and path attain distinct bounds and are non-isomorphic.
example :
    ¬ Nonempty (SimpleGraph.starGraph (0 : Fin 4) ≃g SimpleGraph.pathGraph 4) := by
  intro ⟨e⟩
  have h4 := (SimpleGraph.extremal_hosoyaIndex_of_isTree (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.isTree_starGraph 0)).2.2.2.1 (by decide)
  have hc : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hz := h4.mpr ⟨e.trans (castPath hc.symm)⟩
  rw [SimpleGraph.hosoyaIndex_starGraph, hc] at hz
  exact absurd hz (by decide)

-- A 5-vertex tree with strict intermediate Hosoya index `5 < 7 < 8`, isomorphic to neither.
private def yTree5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)

private instance instYTree5AdjDecidableRel : DecidableRel yTree5.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)).Adj

private theorem yTree5_isTree : yTree5.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h1 : ∀ x : Fin 5, yTree5.Reachable x 1 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact .refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : yTree5.Adj 3 2)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h1 a).trans (h1 b).symm
  · rw [← yTree5.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

example : yTree5.hosoyaIndex = 7 := by
  decide +kernel

example : ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g SimpleGraph.starGraph c)) ∧
    ¬ Nonempty (yTree5 ≃g SimpleGraph.pathGraph 5) := by
  have h := SimpleGraph.extremal_hosoyaIndex_of_isTree yTree5 yTree5_isTree
  have hz : yTree5.hosoyaIndex = 7 := by decide +kernel
  constructor
  · intro hc
    have hlow := (h.2.2.1 (by decide)).mpr hc
    simp only [Fintype.card_fin] at hlow
    omega
  · intro hp
    obtain ⟨e⟩ := hp
    have hc : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    have hupp := (h.2.2.2.1 (by decide)).mpr ⟨e.trans (castPath hc.symm)⟩
    simp only [hc] at hupp
    have hfib : Nat.fib (5 + 1) = 8 := by decide
    omega

end MathlibExtTest.Combinatorics.SimpleGraph.HosoyaIndexTreeExtremality
