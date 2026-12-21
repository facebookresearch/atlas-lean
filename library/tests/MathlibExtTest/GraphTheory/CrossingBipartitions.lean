/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CrossingBipartitions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open SimpleGraph MathlibExt.GraphTheory.CrossingBipartitionsWanted

namespace CrossingBipartitionsTest

private abbrev V := Fin 4
private abbrev cuts := crossingBipartitions V
private abbrev S : Set V := {0, 1}
private abbrev T : Set V := {1, 2}

-- A four-cycle of corner witnesses: complementing either representative still crosses.
private theorem crossing : cuts.Crosses S T :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩⟩

example : cuts.Crosses Sᶜ T := ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩

-- No choice of extra tree nodes or non-injective labelling can display this crossing pair.
example {W : Type} [Finite W] (H : SimpleGraph W) (hH : H.IsTree) (f : V → W)
    (bij : Set.BijOn (fun e : Sym2 W ↦ {x | ¬(H.deleteEdges {e}).Reachable (f 3) (f x)})
      H.edgeSet (awayShore 3 '' ({S, T} : Set (Set V))))
    (same : ∀ x y, f x = f y ↔ ∀ A ∈ ({S, T} : Set (Set V)), (x ∈ A ↔ y ∈ A)) : False := by
  have proper : ∀ A ∈ ({S, T} : Set (Set V)), A.Nonempty ∧ Aᶜ.Nonempty := by
    rintro _ (rfl | h)
    · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩
    · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩
  have free := (crossingFree_iff_structural_tree 3 {S, T} proper).mpr
    ⟨W, inferInstance, H, f, hH, bij, same⟩
  exact ((cuts.crossingFree_iff _).mp free S (by simp) T (by simp)) crossing

-- Nonempty complementary representatives describe only one actual split. Vertices 0 and 1
-- lie on the same side of it and must be sent to the same node; vertex 2 must be sent elsewhere.
example : ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (f : V → W), H.IsTree ∧
    H.edgeSet.ncard = 1 ∧ f 0 = f 1 ∧ f 0 ≠ f 2 := by
  classical
  let F : Set (Set V) := {S, Sᶜ}
  have side : awayShore (3 : V) '' F = {S} := by
    simp [awayShore, F, S]
  have lam : cuts.CrossingFree F := by
    rw [crossingFree_iff_rooted_laminar 3 F, side]; simp
  have proper : ∀ A ∈ F, A.Nonempty ∧ Aᶜ.Nonempty := by
    rintro _ (rfl | h)
    · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩
    · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  obtain ⟨W, fin, H, f, tree, bij, same⟩ := (crossingFree_iff_structural_tree 3 F proper).mp lam
  have size := Nat.card_congr bij.equiv
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, side, Set.ncard_singleton] at size
  refine ⟨W, fin, H, f, tree, size, (same 0 1).mpr ?_, ?_⟩
  · rintro _ (rfl | h)
    · decide
    · obtain rfl := Set.mem_singleton_iff.mp h; decide
  · intro eq
    have h := (same 0 2).mp eq S (by simp [F])
    exact (by decide : (2 : V) ∉ S) (h.mp (by decide))

-- All four singleton splits require four different tree edges and hence five tree vertices.
-- The family cannot be represented exactly with every tree vertex labelled by an original one.
example : ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (f : V → W),
    H.IsTree ∧ Nat.card W = 5 ∧ ¬ Function.Surjective f := by
  classical
  let F : Set (Set V) := Set.range (fun i : V ↦ ({i} : Set V))
  have proper : ∀ A ∈ F, A.Nonempty ∧ Aᶜ.Nonempty := by
    rintro _ ⟨i, rfl⟩; obtain ⟨j, ne⟩ := exists_ne i
    exact ⟨⟨i, rfl⟩, ⟨j, ne⟩⟩
  have free : cuts.CrossingFree F := by
    apply (cuts.crossingFree_iff _).mpr
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨⟨x, hi, hj⟩, ⟨y, hy, hn⟩, _⟩
    exact hn ((Set.mem_singleton_iff.mp hy).trans ((Set.mem_singleton_iff.mp hi).symm.trans hj))
  obtain ⟨W, fin, H, f, tree, bij, _⟩ := (crossingFree_iff_structural_tree 3 F proper).mp free
  let φ := fun i : V ↦ awayShore 3 ({i} : Set V)
  have inject : Function.Injective φ := by
    intro i j he
    have check : ∀ i j : V, (∀ x : V, (if 3 = i then x ≠ i else x = i) ↔
        (if 3 = j then x ≠ j else x = j)) → i = j := by decide
    apply check; intro x
    have same := Set.ext_iff.mp he x
    have entry (a : V) : x ∈ φ a ↔ (if 3 = a then x ≠ a else x = a) := by
      dsimp [φ, awayShore]; simp only [Set.mem_singleton_iff]; split <;> rfl
    exact (entry i).symm.trans (same.trans (entry j))
  have eq : awayShore (3 : V) '' F = Set.range φ := by
    ext A; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨{i}, ⟨i, rfl⟩, rfl⟩
  have card := Nat.card_congr bij.equiv
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, eq, Set.ncard_range_of_injective inject,
    Nat.card_fin] at card
  have edges := tree.ncard_edgeSet_add_one
  refine ⟨W, fin, H, f, tree, by omega, ?_⟩
  intro onto
  have le := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_fin] at le; omega

-- The two uncrossing slacks need not coincide: the opposite corner pairs have weights 3 and 7.
private def w (e : Sym2 V) : ℝ := if e = s(0, 2) then 3 else if e = s(1, 3) then 7 else 0

example : let c := fun A : Set V ↦ weightBetween (⊤ : SimpleGraph V) w A Aᶜ
    c S + c T - c (S ∩ T) - c (S ∪ T) = 6 ∧ c S + c T - c (S \ T) - c (T \ S) = 14 := by
  intro c
  obtain ⟨sub, pos⟩ := cut_uncrossing_identities (⊤ : SimpleGraph V) w S T
  have costs (a b : V) (h : a ≠ b) : weightBetween (⊤ : SimpleGraph V) w {a} {b} = w s(a, b) := by
    classical
    simp only [weightBetween, Fintype.sum_prod_type, Set.mem_singleton_iff, top_adj]
    rw [Finset.sum_eq_single a] <;> simp
    · rw [Finset.sum_eq_single b] <;> simp_all
    · intro x hxa; simp [hxa]
  have p : S \ T = {0} := by ext x; fin_cases x <;> decide
  have q : T \ S = {2} := by ext x; fin_cases x <;> decide
  have i : S ∩ T = {1} := by ext x; fin_cases x <;> decide
  have u : (S ∪ T)ᶜ = {3} := by ext x; fin_cases x <;> decide
  change c S + c T = c _ + c _ + 2 * weightBetween _ _ _ _ at sub pos
  rw [p, q, costs 0 2 (by decide)] at sub
  rw [i, u, costs 1 3 (by decide)] at pos
  have w1 : w s(0, 2) = 3 := by simp [w]
  have w2 : w s(1, 3) = 7 := by simp [w]
  rw [w1] at sub; rw [w2] at pos
  constructor <;> linarith

end CrossingBipartitionsTest
