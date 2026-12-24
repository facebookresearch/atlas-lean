/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ParsimonyRegraft
import Mathlib.Tactic.Linarith

/-!
# The state count in maximum parsimony distance

On a square grid of taxa, a character taking one state per row outperforms every character
using fewer states on a suitable pair of binary trees.

Page credit: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic
trees*, arXiv:1402.1553 (2014), §3 (not read; unverified).
-/

public section

namespace Phylogenetics.ParsimonySplits

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

local notation "shape" T:arg => ofBinaryRestriction T (Function.Embedding.refl _)

omit [Fintype I] in
private lemma binary_with_fibres [Finite I] [Nontrivial I] (hX : 1 < Fintype.card X) (g : X → I)
    (hg : Function.Surjective g) : ∃ T : UnrootedBinaryTree X,
    ∀ i, (univ.filter fun x => g x = i) ∈ (shape T).val := by
  let := Fintype.ofFinite I
  let C (i : I) := univ.filter fun x => g x = i
  have hn : ∀ A ∈ univ.image C, A.Nonempty ∧ Aᶜ.Nonempty := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.mp hA
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x, hx⟩ := hg i
    obtain ⟨y, hy⟩ := hg j
    exact ⟨⟨x, by simp [C, hx]⟩, y, by simp [C, hy, hj]⟩
  have hc : ∀ A ∈ univ.image C, ∀ B ∈ univ.image C, Compatible A B := by
    intro A hA B hB
    obtain ⟨i, -, rfl⟩ := mem_image.mp hA
    obtain ⟨j, -, rfl⟩ := mem_image.mp hB
    by_cases h : i = j
    · subst j
      exact Or.inr (Or.inl disjoint_compl_right)
    · exact Or.inl (disjoint_left.mpr fun x hx hy =>
        h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  obtain ⟨T, ht⟩ := (splits_equivalence hX _ hn).mpr hc
  refine ⟨T, fun i => ?_⟩
  rw [ofBinaryRestriction_id]
  exact mem_insert_of_mem (mem_insert_of_mem (ht (mem_image_of_mem _ (mem_univ i))))

-- Charge a selected split to each column it separates. Compatibility with column splits
-- means a given split can receive at most one charge.
private lemma grid_lower_parsimony (U : UnrootedBinaryTree (I × I))
    (hu : ∀ j, (univ.filter fun x : I × I => x.2 = j) ∈ (shape U).val) :
    Fintype.card I * (Fintype.card I - 1) ≤ splitParsimony (shape U) Prod.fst := by
  classical
  obtain ⟨D, hd, hc, hf⟩ := (splitParsimony_le_iff (shape U) Prod.fst _).mp le_rfl
  let parts := fun j => D.filter fun B => ¬ ∀ x y : I, (x, j) ∈ B ↔ (y, j) ∈ B
  have hpair : (↑(univ : Finset I) : Set I).PairwiseDisjoint parts := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    intro B hj hk
    obtain ⟨hb, hn⟩ := mem_filter.mp hj
    apply (mem_filter.mp hk).2
    have hcomp := (shape U).property.2.2.2 _ (hu j) B (hd hb)
    let A := univ.filter fun x : I × I => x.2 = j
    have hin (x : I) : (x, j) ∈ A := by simp [A]
    have hout (x : I) : (x, k) ∈ Aᶜ := by simp [A, hjk.symm]
    rcases hcomp with h | h | h | h
    · exact (hn fun x y => iff_of_false (disjoint_left.mp h (hin x))
        (disjoint_left.mp h (hin y))).elim
    · rw [disjoint_compl_right_iff] at h
      exact (hn fun x y => iff_of_true (h (hin x)) (h (hin y))).elim
    · exact fun x y => iff_of_false (disjoint_left.mp h (hout x)) (disjoint_left.mp h (hout y))
    · rw [disjoint_compl_right_iff] at h
      exact fun x y => iff_of_true (h (hout x)) (h (hout y))
  have hpart (j : I) : Fintype.card I - 1 ≤ (parts j).card := by
    let i : I ↪ I × I := ⟨fun x => (x, j), fun _ _ h => congrArg Prod.fst h⟩
    let q := ofBinaryRestriction U i
    let trace (B : Finset (I × I)) := univ.filter fun x => i x ∈ B
    have hl := parsimony_card_le q (id : I → I)
    rw [Set.range_id, Set.ncard_univ, Nat.card_eq_fintype_card] at hl
    have he : splitParsimony q id ≤ (parts j).card := by
      refine (splitParsimony_le_iff _ _ _).mpr ⟨(parts j).image trace, ?_, card_image_le, ?_⟩
      · intro A ha
        obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
        exact (mem_ofBinaryRestriction U i _).mpr
          ⟨B, hd (mem_filter.mp hb).1, by simp [trace]⟩
      · intro x y hxy
        apply hf (x, j) (y, j)
        intro B hb
        by_cases hm : ∀ a b : I, (a, j) ∈ B ↔ (b, j) ∈ B
        · exact hm x y
        change i x ∈ B ↔ i y ∈ B
        simpa only [trace, mem_filter, mem_univ, true_and] using hxy (trace B) (mem_image_of_mem _
          (show B ∈ parts j from mem_filter.mpr ⟨hb, hm⟩))
    omega
  have hsub : univ.biUnion parts ⊆ D := biUnion_subset.mpr fun _ _ => filter_subset _ _
  calc
    _ = ∑ _ : I, (Fintype.card I - 1) := by simp
    _ ≤ ∑ j : I, (parts j).card := sum_le_sum fun j _ => hpart j
    _ = (univ.biUnion parts).card := (card_biUnion hpair).symm
    _ ≤ _ := (card_le_card hsub).trans hc

/-- For every `r > 1`, two binary trees on `(r + 1)²` taxa admit a character using exactly
`r + 1` states whose absolute score difference is at least `r²` and strictly exceeds that of
every character using at most `r` states. -/
theorem parsimony_state_gap (r : ℕ) (hr : 1 < r) :
    ∃ (T U : UnrootedBinaryTree (Fin (r + 1) × Fin (r + 1)))
      (f : Fin (r + 1) × Fin (r + 1) → Fin (r + 1)), Function.Surjective f ∧
      r ^ 2 ≤ Nat.dist (splitParsimony (shape T) f) (splitParsimony (shape U) f) ∧
      ∀ (S : Type) (g : Fin (r + 1) × Fin (r + 1) → S), (Set.range g).ncard ≤ r →
        Nat.dist (splitParsimony (shape T) g) (splitParsimony (shape U) g) <
          Nat.dist (splitParsimony (shape T) f) (splitParsimony (shape U) f) := by
  let I := Fin (r + 1)
  have hcard : Fintype.card I = r + 1 := Fintype.card_fin _
  have hn : Fintype.card (I × I) = (r + 1) ^ 2 := by rw [Fintype.card_prod, hcard, sq]
  have hx : 1 < Fintype.card (I × I) := by rw [hn]; nlinarith
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hfst : Function.Surjective (Prod.fst : I × I → I) := fun x => ⟨(x, x), rfl⟩
  obtain ⟨T, ht⟩ := binary_with_fibres hx Prod.fst hfst
  obtain ⟨U, hu⟩ := binary_with_fibres hx Prod.snd (fun x => ⟨(x, x), rfl⟩)
  have hl := grid_lower_parsimony U hu
  rw [hcard] at hl
  have hle : splitParsimony (shape T) Prod.fst ≤ r := by
    let row := fun i : I => univ.filter fun x : I × I => x.1 = i
    refine (splitParsimony_le_iff _ _ _).mpr ⟨(univ.erase (0 : I)).image row, ?_, ?_, ?_⟩
    · intro A ha
      obtain ⟨i, -, rfl⟩ := mem_image.mp ha
      exact ht i
    · exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ _), card_univ, hcard]; omega)
    · intro x y he
      by_cases hx : x.1 = 0
      · by_cases hy : y.1 = 0
        · exact hx.trans hy.symm
        exact (mem_filter.mp ((he _ (mem_image_of_mem row
          (mem_erase.mpr ⟨hy, mem_univ _⟩))).mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩))).2
      exact (mem_filter.mp ((he _ (mem_image_of_mem row
        (mem_erase.mpr ⟨hx, mem_univ _⟩))).mp (mem_filter.mpr ⟨mem_univ _, rfl⟩))).2.symm
  have hgap : r ^ 2 ≤ Nat.dist (splitParsimony (shape T) Prod.fst)
      (splitParsimony (shape U) Prod.fst) := by
    rw [Nat.add_sub_cancel] at hl
    unfold Nat.dist
    rw [Nat.add_mul, one_mul] at hl
    rw [sq]
    omega
  exact ⟨T, U, Prod.fst, hfst, hgap, fun _ g hg =>
    lt_of_lt_of_le (strict_parsimony_gap hn _ _ g hg) hgap⟩

end Phylogenetics.ParsimonySplits
