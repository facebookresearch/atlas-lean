/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.JohnsonKneserAutomorphisms
import Mathlib.Data.Fintype.Perm

namespace JohnsonKneserAutomorphismsTest
open SimpleGraph JohnsonSymmetry Finset

-- The full automorphism group of KG(5,2) (the Petersen graph) has order 120.
-- In the middle level of the Johnson graph the extra factor instead doubles the order.
example : Nat.card (MetaMathlibExt.kneserGraph 5 2 ≃g MetaMathlibExt.kneserGraph 5 2) = 120 := by
  rw [← Nat.card_congr (kneserGroup (by decide : 0 < 2) (by decide : 2 * 2 < 5)).toEquiv]
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
example : Nat.card (johnsonGraph 5 2 ≃g johnsonGraph 5 2) = 120 := by
  rw [← Nat.card_congr (johnsonGroup (by decide : 0 < 2) (by decide : 2 * 2 < 5)).toEquiv]
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
example : Nat.card (johnsonGraph 4 2 ≃g johnsonGraph 4 2) = 48 := by
  rw [← Nat.card_congr (middleGroup (by decide : 2 ≤ 2) (by decide : 4 = 2 * 2)).toEquiv,
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]; decide

private abbrev Triple (n : ℕ) := {s : Finset (Fin n) // s.card = 3}
private abbrev a₇ : Triple 7 := ⟨{0, 1, 2}, by decide⟩
private abbrev b₇ : Triple 7 := ⟨{0, 1, 3}, by decide⟩
private abbrev c₇ : Triple 7 := ⟨{0, 3, 4}, by decide⟩
example : ((MetaMathlibExt.kneserGraph 7 3).commonNeighbors a₇ b₇).ncard = 1 ∧
    ((MetaMathlibExt.kneserGraph 7 3).commonNeighbors a₇ c₇).ncard = 0 := by
  rw [kneser_common (by decide : 0 < 3), kneser_common (by decide : 0 < 3)]; decide +kernel

-- J(4,2): swap labels 0 and 2, then take the complement.
private abbrev u : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
example : (middleForm (by decide : 4 = 2 * 2) (Equiv.swap 0 2, true) u).val = {0, 3} := by
  rw [middleForm_apply]; decide +kernel

-- KG(6,3): swap just one complementary pair and fix all other vertices. This
-- preserves every matching edge but not Johnson adjacency on the same triples.
private abbrev a : Triple 6 := ⟨{0, 1, 2}, by decide⟩
private abbrev b : Triple 6 := ⟨{3, 4, 5}, by decide⟩
private abbrev z : Triple 6 := ⟨{0, 1, 3}, by decide⟩
private abbrev kg := MetaMathlibExt.kneserGraph 6 3
private abbrev jg := johnsonGraph 6 3
private instance instDecidableKgAdj : DecidableRel kg.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x.val ∩ y.val).card = 0))
private instance instDecidableJgAdj : DecidableRel jg.Adj := fun x y => inferInstanceAs
  (Decidable ((x.val ∩ y.val).card + 1 = 3))
private def switch : kg ≃g kg where
  toEquiv := Equiv.swap a b
  map_rel_iff' := by
    have test : ∀ x y : Triple 6, kg.Adj (Equiv.swap a b x) (Equiv.swap a b y) ↔ kg.Adj x y := by
      decide +kernel
    intro x y; exact test x y
private lemma not_johnson : ¬∃ g : jg ≃g jg, ∀ x, g x = switch x := by
  rintro ⟨g, same⟩; have h := g.map_adj_iff.mpr (by decide +kernel : jg.Adj a z)
  rw [same, same] at h; exact (by decide +kernel : ¬jg.Adj (switch a) (switch z)) h
example : ¬∃ σ : Equiv.Perm (Fin 6), ∀ x : Triple 6, (switch x).val = x.val.map σ.toEmbedding := by
  rintro ⟨σ, h⟩; apply not_johnson; refine ⟨relabel σ 3, fun x => Subtype.ext ?_⟩
  rw [relabel_apply]; exact (h x).symm

-- At J(2,1) the star of the empty center and the top of the full pair coincide.
private abbrev emptyCenter : {s : Finset (Fin 2) // s.card = 0} := ⟨∅, rfl⟩
private abbrev fullPair : {s : Finset (Fin 2) // s.card = 0 + 2} := ⟨univ, by decide⟩

example : star emptyCenter = top 2 0 fullPair := by
  have total : (univ : Finset {s : Finset (Fin 2) // s.card = 0 + 1}).card = 2 := by decide
  have hs := star_card emptyCenter
  have ht := top_card fullPair
  exact (eq_of_subset_of_card_le (subset_univ _) (total.le.trans hs.ge)).trans
    (eq_of_subset_of_card_le (subset_univ _) (total.le.trans ht.ge)).symm

end JohnsonKneserAutomorphismsTest
