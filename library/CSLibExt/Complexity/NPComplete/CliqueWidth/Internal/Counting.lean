/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Chains
import Mathlib.Tactic.Linarith

/-!
# Cliques and chains

Internal module for the reduction from SAT to CLIQUE-WIDTH. The relation `cross f` between two
cliques is built from a finite family `f` of pairs of elements of a finite set `N`. Each of the `n`
elements of `N` has `a = 4 k² - 4` vertices in the first clique and `4 k²` in the second. When `f`
lists every pair `(v, v)`, a set of `k` elements of `N` with all its pairs listed gives a chain of
width `width n p a k` (`hasChain_of_clique`). When `f` is injective and `1 ≤ k < n`, a chain that is
wider by three gives such a set (`exists_clique_of_hasChain`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal

open Finset Relation

variable {N P I J : Type}

-- The first clique has the vertices `(v, i)`, adjacent to the vertices `(v, j)` of the second, and
-- four vertices for each listed pair `(u, w)`, adjacent to all `(u, j)` and `(w, j)`. The remaining
-- vertices of the second clique are adjacent to those of the listed pairs.
def cross (f : P → N × N) : N × I ⊕ P × Fin 4 → N × J ⊕ I → Prop
  | .inl p, .inl q => p.1 = q.1
  | .inl _, .inr _ => False
  | .inr p, .inl q => q.1 = (f p.1).1 ∨ q.1 = (f p.1).2
  | .inr _, .inr _ => True

-- The width for `n` elements, `p` listed pairs and `a` copies.
def width (n p a k : ℕ) : ℕ := n * a + 4 * p + a + 4 * k

variable {f : P → N × N} {k : ℕ} [Fintype P]

open Classical in
-- The listed pairs with both members in `W`.
private noncomputable def inside (f : P → N × N) (W : Finset N) : Finset P :=
  univ.filter fun p => (f p).1 ∈ W ∧ (f p).2 ∈ W

private theorem mem_inside {W : Finset N} {p : P} :
    p ∈ inside f W ↔ (f p).1 ∈ W ∧ (f p).2 ∈ W := by
  simp [inside]

variable [Fintype J]

private theorem card_block (W : Finset N) :
    ((W ×ˢ (univ : Finset J)).disjSum (∅ : Finset I)).card = W.card * Fintype.card J := by
  simp [card_product]

variable [Fintype I]

private theorem card_blocks (W : Finset N) :
    ((W ×ˢ (univ : Finset J)).disjSum (univ : Finset I)).card =
      W.card * Fintype.card J + Fintype.card I := by
  simp [card_disjSum, card_product]

-- A set `W` around a clique `C` contains the pairs of `C` and `(v, v)` for the other elements.
private theorem le_card_inside (hf : ∀ v, (v, v) ∈ Set.range f) {C W : Finset N} (hC : C.card = k)
    (h : ∀ u ∈ C, ∀ w ∈ C, (u, w) ∈ Set.range f) (hW : C ⊆ W) :
    k ^ 2 + W.card ≤ (inside f W).card + k := by
  classical
  let diag : N ↪ N × N := ⟨fun v => (v, v), fun a b h => congrArg Prod.fst h⟩
  have hd : Disjoint (C ×ˢ C) ((W \ C).map diag) := by
    rw [disjoint_left]
    rintro _ hu hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    exact (mem_sdiff.mp hv).2 (mem_product.mp hu).1
  have hs : C ×ˢ C ∪ (W \ C).map diag ⊆ (inside f W).image f := by
    intro q hq
    have key : q ∈ Set.range f ∧ q.1 ∈ W ∧ q.2 ∈ W := by
      rcases mem_union.mp hq with hq | hq
      · obtain ⟨hu, hw⟩ := mem_product.mp hq
        exact ⟨h _ hu _ hw, hW hu, hW hw⟩
      · obtain ⟨v, hv, rfl⟩ := mem_map.mp hq
        exact ⟨hf v, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).1⟩
    obtain ⟨⟨p, rfl⟩, hp⟩ := key
    exact mem_image_of_mem f (mem_inside.mpr hp)
  have h₁ := (card_le_card hs).trans card_image_le
  have h₂ := card_le_card hW
  rw [card_union_of_disjoint hd, card_product, card_map, card_sdiff_of_subset hW, hC] at h₁
  rw [hC] at h₂
  rw [sq]
  omega

variable [Fintype N]

theorem card_first_le (k : ℕ) : Fintype.card (N × I ⊕ P × Fin 4) ≤
    width (Fintype.card N) (Fintype.card P) (Fintype.card I) k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, width]
  omega

/-! ### From a clique to a chain -/

-- With the copies of `W` in the chain, the first vertices of the elements of `W` are done.
private theorem outer_block [DecidableEq N] (W : Finset N) :
    (outer (cross f) ((W ×ˢ (univ : Finset J)).disjSum (∅ : Finset I))).card ≤
      (Wᶜ).card * Fintype.card I + 4 * Fintype.card P := by
  have hs : outer (cross f) ((W ×ˢ (univ : Finset J)).disjSum (∅ : Finset I)) ⊆
      (Wᶜ ×ˢ (univ : Finset I)).disjSum univ := by
    rintro (⟨v, i⟩ | p) h
    · obtain ⟨⟨w, x⟩ | j, hb, hr⟩ := mem_outer.mp h
      · obtain rfl : v = w := hr
        simpa using hb
      · exact hr.elim
    · simp
  refine (card_le_card hs).trans_eq ?_
  rw [card_disjSum, card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin,
    mul_comm 4]

-- With the last vertices in the chain too, the vertices of the pairs inside `W` are done as well.
private theorem outer_blocks [DecidableEq N] [DecidableEq P] (W : Finset N) :
    (outer (cross f) ((W ×ˢ (univ : Finset J)).disjSum (univ : Finset I))).card ≤
      (Wᶜ).card * Fintype.card I + 4 * ((inside f W)ᶜ).card := by
  have hs : outer (cross f) ((W ×ˢ (univ : Finset J)).disjSum (univ : Finset I)) ⊆
      (Wᶜ ×ˢ (univ : Finset I)).disjSum ((inside f W)ᶜ ×ˢ univ) := by
    rintro (⟨v, i⟩ | ⟨p, i⟩) h
    · obtain ⟨⟨w, x⟩ | j, hb, hr⟩ := mem_outer.mp h
      · obtain rfl : v = w := hr
        simpa using hb
      · exact hr.elim
    · obtain ⟨⟨v, x⟩ | j, hb, hr⟩ := mem_outer.mp h
      · have hv : v ∉ W := by simpa using hb
        rw [inr_mem_disjSum, mem_product, mem_compl, mem_inside]
        refine ⟨fun hp => ?_, mem_univ _⟩
        obtain rfl | rfl : v = (f p).1 ∨ v = (f p).2 := hr
        · exact hv hp.1
        · exact hv hp.2
      · simp at hb
  refine (card_le_card hs).trans_eq ?_
  rw [card_disjSum, card_product, card_product, card_univ, card_univ, Fintype.card_fin, mul_comm 4]

theorem hasChain_of_clique (hJ : Fintype.card J = Fintype.card I + 4)
    (hI : Fintype.card I + 4 = 4 * k ^ 2) (hf : ∀ v, (v, v) ∈ Set.range f) {C : Finset N}
    (hC : C.card = k) (h : ∀ u ∈ C, ∀ w ∈ C, (u, w) ∈ Set.range f) :
    HasChain (cross (I := I) (J := J) f)
      (width (Fintype.card N) (Fintype.card P) (Fintype.card I) k) := by
  classical
  let t := width (Fintype.card N) (Fintype.card P) (Fintype.card I) k
  have low (W : Finset N) (hW : W ⊆ C) : ReflTransGen (Step (cross (I := I) (J := J) f) t) ∅
      ((W ×ˢ (univ : Finset J)).disjSum (∅ : Finset I)) := by
    induction W using Finset.induction_on with
    | empty => rw [empty_product, empty_disjSum, map_empty]
    | insert v W hv ih =>
      refine (ih ((subset_insert _ _).trans hW)).tail
        ⟨disjSum_mono (product_subset_product (subset_insert _ _) Subset.rfl) Subset.rfl, ?_⟩
      have h₁ := outer_block (f := f) (I := I) (J := J) W
      have h₂ := card_le_card hW
      rw [card_insert_of_notMem hv, hC] at h₂
      rw [card_block, card_insert_of_notMem hv, hJ]
      simp only [t, width]
      rw [← card_add_card_compl W]
      nlinarith
  have mid : Step (cross (I := I) (J := J) f) t ((C ×ˢ (univ : Finset J)).disjSum (∅ : Finset I))
      ((C ×ˢ (univ : Finset J)).disjSum (univ : Finset I)) := by
    refine ⟨disjSum_mono Subset.rfl (empty_subset _), ?_⟩
    have h₁ := outer_block (f := f) (I := I) (J := J) C
    rw [card_blocks, hJ]
    simp only [t, width]
    rw [← card_add_card_compl C, hC]
    nlinarith
  have high (W : Finset N) : ReflTransGen (Step (cross (I := I) (J := J) f) t) ∅
      (((W ∪ C) ×ˢ (univ : Finset J)).disjSum (univ : Finset I)) := by
    induction W using Finset.induction_on with
    | empty => simpa using (low C Subset.rfl).tail mid
    | insert v W hv ih =>
      rw [insert_union]
      by_cases hv' : v ∈ W ∪ C
      · rwa [insert_eq_of_mem hv']
      refine ih.tail
        ⟨disjSum_mono (product_subset_product (subset_insert _ _) Subset.rfl) Subset.rfl, ?_⟩
      have h₁ := outer_blocks (f := f) (I := I) (J := J) (W ∪ C)
      have h₂ := le_card_inside hf hC h (subset_union_right (s₁ := W))
      rw [card_blocks, card_insert_of_notMem hv', hJ]
      simp only [t, width]
      rw [← card_add_card_compl (W ∪ C), ← card_add_card_compl (inside f (W ∪ C))]
      nlinarith
  simpa [HasChain, t] using high univ

/-! ### From a chain to a clique -/

open Classical in
-- The elements of `N` with all their copies in `S`.
private noncomputable def filled (S : Finset (N × J ⊕ I)) : Finset N :=
  univ.filter fun v => ∀ x, .inl (v, x) ∈ S

omit [Fintype I] in
private theorem mem_filled {S : Finset (N × J ⊕ I)} {v : N} :
    v ∈ filled S ↔ ∀ x, .inl (v, x) ∈ S := by
  simp [filled]

omit [Fintype I] in
private theorem exists_missing {S : Finset (N × J ⊕ I)} {v : N} (hv : v ∉ filled S) :
    ∃ x, .inl (v, x) ∉ S := by
  by_contra! h
  exact hv (mem_filled.mpr h)

-- While one of the last vertices is missing from `S`, the vertices of all pairs are needed.
private theorem le_outer [DecidableEq N] {S : Finset (N × J ⊕ I)} {i : I} (hi : .inr i ∉ S) :
    (filled S)ᶜ.card * Fintype.card I + 4 * Fintype.card P ≤ (outer (cross f) S).card := by
  have hs : ((filled S)ᶜ ×ˢ (univ : Finset I)).disjSum univ ⊆ outer (cross f) S := by
    rintro (⟨u, i⟩ | p) hm
    · obtain ⟨y, hy⟩ := exists_missing (v := u) (by simpa using hm)
      exact mem_outer.mpr ⟨_, hy, rfl⟩
    · exact mem_outer.mpr ⟨_, hi, trivial⟩
  refine Eq.trans_le ?_ (card_le_card hs)
  rw [card_disjSum, card_product, card_univ, card_univ, Fintype.card_prod, Fintype.card_fin,
    mul_comm 4]

-- The vertices of a pair are needed unless both its members have all their copies in `S`.
private theorem le_outer_inside [DecidableEq N] [DecidableEq P] (S : Finset (N × J ⊕ I)) :
    (filled S)ᶜ.card * Fintype.card I + 4 * (inside f (filled S))ᶜ.card ≤
      (outer (cross f) S).card := by
  have hs : ((filled S)ᶜ ×ˢ (univ : Finset I)).disjSum ((inside f (filled S))ᶜ ×ˢ univ) ⊆
      outer (cross f) S := by
    rintro (⟨u, i⟩ | ⟨p, i⟩) hm
    · obtain ⟨y, hy⟩ := exists_missing (v := u) (by simpa using hm)
      exact mem_outer.mpr ⟨_, hy, rfl⟩
    · rw [inr_mem_disjSum, mem_product, mem_compl, mem_inside, not_and_or] at hm
      rcases hm.1 with hu | hu
      · obtain ⟨y, hy⟩ := exists_missing hu
        exact mem_outer.mpr ⟨_, hy, .inl rfl⟩
      · obtain ⟨y, hy⟩ := exists_missing hu
        exact mem_outer.mpr ⟨_, hy, .inr rfl⟩
  refine Eq.trans_le ?_ (card_le_card hs)
  rw [card_disjSum, card_product, card_product, card_univ, card_univ, Fintype.card_fin, mul_comm 4]

-- Without a clique, no step brings all copies of more than `k` elements into the chain.
private theorem filled_step (hJ : Fintype.card J = Fintype.card I + 4)
    (hI : Fintype.card I + 4 = 4 * k ^ 2) (hk : 1 ≤ k) (hf : Function.Injective f)
    (hn : ¬ ∃ C : Finset N, C.card = k ∧ ∀ u ∈ C, ∀ w ∈ C, (u, w) ∈ Set.range f)
    {S S' : Finset (N × J ⊕ I)} (hS : (filled S).card ≤ k) (h : Step (cross f)
      (width (Fintype.card N) (Fintype.card P) (Fintype.card I) k + 3) S S') :
    (filled S').card ≤ k := by
  classical
  obtain ⟨hs, hle⟩ := h
  by_contra! hS'
  have more := Nat.mul_le_mul_right (Fintype.card J) (Nat.succ_le_of_lt hS')
  rw [hJ] at more
  unfold width at hle
  rw [← card_add_card_compl (filled S)] at hle
  by_cases hz : ∀ i, .inr i ∈ S
  · have h₁ := le_outer_inside (f := f) S
    have h₂ : (filled S').card * Fintype.card J + Fintype.card I ≤ S'.card := by
      rw [← card_blocks]
      refine card_le_card ?_
      rintro (⟨u, y⟩ | i) hm
      · exact mem_filled.mp (mem_product.mp (inl_mem_disjSum.mp hm)).1 y
      · exact hs (hz i)
    have hsub : (inside f (filled S)).image f ⊆ filled S ×ˢ filled S := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact mem_product.mpr (mem_inside.mp hp)
    have h₃ := card_le_card hsub
    rw [card_image_of_injective _ hf, card_product] at h₃
    rw [hJ] at h₂
    rw [← card_add_card_compl (inside f (filled S))] at hle
    have key : (k + 1) * Fintype.card I + 1 ≤
        (filled S).card * Fintype.card I + 4 * (inside f (filled S)).card := by
      nlinarith
    have hW : (filled S).card = k := by
      by_contra hne
      have : (filled S).card + 1 ≤ k := by omega
      nlinarith
    refine hn ⟨filled S, hW, fun u hu w hw => ?_⟩
    have full := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ hf, card_product]
      rw [hW] at key ⊢
      nlinarith)
    obtain ⟨p, -, hp⟩ := mem_image.mp (full.ge ((mem_product (p := (u, w))).mpr ⟨hu, hw⟩))
    exact ⟨p, hp⟩
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have h₁ := le_outer (f := f) hi
    have h₂ : (filled S').card * Fintype.card J ≤ S'.card := by
      rw [← card_block (I := I)]
      refine card_le_card ?_
      rintro (⟨u, y⟩ | i) hm
      · exact mem_filled.mp (mem_product.mp (inl_mem_disjSum.mp hm)).1 y
      · simp at hm
    rw [hJ] at h₂
    have := Nat.mul_le_mul_right (Fintype.card I) hS
    nlinarith

theorem exists_clique_of_hasChain (hJ : Fintype.card J = Fintype.card I + 4)
    (hI : Fintype.card I + 4 = 4 * k ^ 2) (hk : 1 ≤ k) (hf : Function.Injective f)
    (hN : k < Fintype.card N) (h : HasChain (cross (I := I) (J := J) f)
      (width (Fintype.card N) (Fintype.card P) (Fintype.card I) k + 3)) :
    ∃ C : Finset N, C.card = k ∧ ∀ u ∈ C, ∀ w ∈ C, (u, w) ∈ Set.range f := by
  by_contra hn
  have go {S : Finset (N × J ⊕ I)} (h : ReflTransGen (Step (cross f)
      (width (Fintype.card N) (Fintype.card P) (Fintype.card I) k + 3)) ∅ S) :
      (filled S).card ≤ k := by
    induction h with
    | refl =>
      have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
      simp [filled]
    | tail _ hs ih => exact filled_step hJ hI hk hf hn ih hs
  have := go h
  rw [show filled (univ : Finset (N × J ⊕ I)) = univ by simp [filled], card_univ] at this
  omega

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal
