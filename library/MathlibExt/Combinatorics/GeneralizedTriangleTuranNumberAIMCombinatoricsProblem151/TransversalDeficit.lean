/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.Design

/-!
# Coupling two transversals

If a majority of the transversals induce a given design, the number that induce a different
family is controlled by the number that fail to induce any design. The proof does not classify
Steiner systems: changing just one representative cannot change one full design into another.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

private lemma agree_off {D E : Finset (Finset (Fin 11))} (hD : IsSteinerSystem 4 5 11 D)
    (hE : IsSteinerSystem 4 5 11 E) (i : Fin 11)
    (h : ∀ B, i ∉ B → (B ∈ D ↔ B ∈ E)) : D = E := by
  suffices aux : ∀ A B, IsSteinerSystem 4 5 11 A → IsSteinerSystem 4 5 11 B →
      (∀ C, i ∉ C → (C ∈ A ↔ C ∈ B)) → A ⊆ B from
    Subset.antisymm (aux D E hD hE h) (aux E D hE hD fun C hc => (h C hc).symm)
  intro A B ha hb he C hc
  by_cases hi : i ∈ C
  · have ht : (C.erase i).card = 4 := by rw [card_erase_of_mem hi, ha.1 C hc]
    obtain ⟨U, ⟨hu, hsub⟩, _⟩ := hb.2 _ ht
    by_cases hiu : i ∈ U
    · have hcu : C ⊆ U := by
        simpa [insert_erase hi] using (insert_subset_iff.mpr ⟨hiu, hsub⟩ : insert i (C.erase i) ⊆ U)
      rwa [eq_of_subset_of_card_le hcu (by rw [hb.1 U hu, ha.1 C hc])]
    · have hu' := (he U hiu).mpr hu
      have heq := (ha.2 _ ht).unique ⟨hc, erase_subset _ _⟩ ⟨hu', hsub⟩
      exact False.elim (hiu (heq ▸ hi))
  · exact (he C hi).mp hc

private def splice {α : Type*} (k : ℕ) (x y : Fin 11 → α) : Fin 11 → α :=
  fun i => if i.val < k then y i else x i

private lemma bad_splice {α : Type*} (G : (Fin 11 → α) → Finset (Finset (Fin 11)))
    (h : ∀ x y : Fin 11 → α, ∀ i, (∀ j, j ≠ i → x j = y j) →
      ∀ B, i ∉ B → (B ∈ G x ↔ B ∈ G y)) (x y : Fin 11 → α) (hne : G x ≠ G y) :
    ∃ k ∈ range 12, ¬ IsSteinerSystem 4 5 11 (G (splice k x y)) := by
  by_contra! hall
  have heq (k : ℕ) (hk : k ≤ 11) : G x = G (splice k x y) := by
    induction k with
    | zero =>
      apply congrArg G
      funext i
      simp [splice]
    | succ k ih =>
      apply (ih (by omega)).trans
      refine agree_off (hall k (mem_range.mpr (by omega)))
        (hall _ (mem_range.mpr (by omega))) ⟨k, hk⟩ (h _ _ _ ?_)
      intro j hj
      have hj' : j.val ≠ k := fun e => hj (Fin.ext e)
      simp only [splice, show j.val < k + 1 ↔ j.val < k by omega]
  apply hne
  refine (heq 11 le_rfl).trans (congrArg G ?_)
  funext i
  simp [splice, i.isLt]

open scoped Classical in
private lemma splice_count {α : Type*} (A : Fin 11 → Finset α) (k : ℕ)
    (B : Finset (Fin 11 → α)) :
    let S := Fintype.piFinset A
    ((S ×ˢ S).filter fun p : (Fin 11 → α) × (Fin 11 → α) =>
      splice k p.1 p.2 ∈ B).card ≤ B.card * S.card := by
  classical
  intro S
  rw [← card_product]
  let swap : (Fin 11 → α) × (Fin 11 → α) → (Fin 11 → α) × (Fin 11 → α) :=
    fun p => (splice k p.1 p.2, splice k p.2 p.1)
  have inv : Function.Involutive swap := by
    rintro ⟨x, y⟩
    ext i <;> simp only [swap, splice] <;> split <;> rfl
  apply card_le_card_of_injOn swap _ inv.injective.injOn
  intro p hp
  obtain ⟨hp, hb⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  refine mem_product.mpr ⟨hb, Fintype.mem_piFinset.mpr fun i => ?_⟩
  change splice k p.2 p.1 i ∈ A i
  unfold splice
  split
  · exact Fintype.mem_piFinset.mp hx i
  · exact Fintype.mem_piFinset.mp hy i

open scoped Classical in
lemma coupling {α : Type*} (A : Fin 11 → Finset α)
    (G : (Fin 11 → α) → Finset (Finset (Fin 11))) (D : Finset (Finset (Fin 11)))
    (h : ∀ x y : Fin 11 → α, ∀ i, (∀ j, j ≠ i → x j = y j) →
      ∀ B, i ∉ B → (B ∈ G x ↔ B ∈ G y))
    (hd : (Fintype.piFinset A).card ≤ 2 * ((Fintype.piFinset A).filter (fun x => G x = D)).card) :
    ((Fintype.piFinset A).filter (fun x => G x ≠ D)).card ≤
      24 * ((Fintype.piFinset A).filter (fun x => ¬ IsSteinerSystem 4 5 11 (G x))).card := by
  let S := Fintype.piFinset A
  let V := S.filter fun x => G x ≠ D
  let W := S.filter fun x => G x = D
  let B := S.filter fun x => ¬ IsSteinerSystem 4 5 11 (G x)
  let M := fun k => (S ×ˢ S).filter fun p : (Fin 11 → α) × (Fin 11 → α) =>
    splice k p.1 p.2 ∈ B
  have hsub : V ×ˢ W ⊆ (range 12).biUnion M := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hx, hv⟩ := mem_filter.mp hx
    obtain ⟨hy, hw⟩ := mem_filter.mp hy
    obtain ⟨k, hk, hbad⟩ := bad_splice G h x y (by rwa [hw])
    refine mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hbad⟩
    change splice k x y i ∈ A i
    unfold splice
    split
    · exact Fintype.mem_piFinset.mp hy i
    · exact Fintype.mem_piFinset.mp hx i
  have hpair : V.card * W.card ≤ 12 * (B.card * S.card) := by
    rw [← card_product]
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul (range 12) (fun k => (M k).card) (B.card * S.card)
      (fun k _ => splice_count A k B)
  change V.card ≤ 24 * B.card
  change S.card ≤ 2 * W.card at hd
  by_cases hs : 0 < S.card
  · apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ ≤ V.card * (2 * W.card) := Nat.mul_le_mul_left _ hd
      _ = 2 * (V.card * W.card) := by ring
      _ ≤ 2 * (12 * (B.card * S.card)) := Nat.mul_le_mul_left 2 hpair
      _ = _ := by ring
  · have hv : V.card ≤ S.card := card_filter_le _ _
    omega

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
