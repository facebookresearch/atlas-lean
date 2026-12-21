/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Hamming spectra under within-block shuffling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and relative Hamming distance, pp. 132–134. Vadhan compares words by coordinate
disagreements. The block-histogram-preserving spectrum uses unnormalized integer distances and is
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlockShuffleHammingSpectrum
open Finset

/-- **Integer distance between binary supports in one block.** Only coordinates
present on precisely one side count. The block-histogram channel may move ones anywhere
in their own block but cannot move one to another block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and relative Hamming distance, pp. 132–134. Vadhan defines relative Hamming
disagreement. This block calculation keeps its integer numerator. -/
def mismatch {I : Type*} [DecidableEq I] (X Y : Finset I) := (X\Y).card+(Y\X).card

private theorem fill {J : Type*} (S : Finset J) (lo hi : J → ℕ)
    (ok : ∀ j ∈ S, lo j ≤ hi j) (t : ℕ) (a : (∑ j ∈ S, lo j) ≤ t) (b : t ≤ ∑ j ∈ S, hi j) :
    ∃ r : J → ℕ,(∀ j ∈ S,lo j ≤ r j ∧ r j ≤ hi j) ∧ (∑ j ∈ S,r j)=t := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => exact ⟨lo,by simp,by simpa [eq_comm] using b⟩
  | @insert j S hj ih =>
    rw [sum_insert hj] at a b
    let z := max (lo j) (t-(∑ k ∈ S,hi k))
    have zlo : lo j ≤ z := le_max_left ..
    have zhi : z ≤ hi j := max_le (ok j (mem_insert_self ..)) (by omega)
    have rest := sum_le_sum (fun k hk ↦ ok k (mem_insert_of_mem hk))
    have za : (∑ k ∈ S,lo k) ≤ t-z := by dsimp [z]; omega
    have zb : t-z ≤ ∑ k ∈ S,hi k := by dsimp [z]; omega
    obtain ⟨r,inc,sz⟩ := ih (fun k hk ↦ ok k (mem_insert_of_mem hk)) (t-z) za zb
    let f := Function.update r j z
    have stay k (hk : k∈S) : f k=r k := Function.update_of_ne (ne_of_mem_of_not_mem hk hj) ..
    refine ⟨f,?_,?_⟩
    · intro k hk; rcases mem_insert.mp hk with rfl|hs
      · simpa [f] using And.intro zlo zhi
      · rw [stay k hs]; exact inc k hs
    · rw [sum_insert hj,sum_congr rfl stay,sz]; simp [f]; dsimp [z]; omega

/-- **The block-shuffle distance spectrum has no parity-compatible holes.** Take
finitely many binary blocks, with a given finite set of sites and a fixed first support in
each. Prescribe the second weight in each block between zero and its site count. A distance
is possible exactly when subtracting twice an integer from the combined weight gives that
distance, with the integer between the sums of the smallest and largest feasible overlaps.
This includes singleton or empty blocks and either all-zero or all-one words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and relative Hamming distance, pp. 132–134. Vadhan compares finite words
coordinatewise. The complete within-block distance spectrum is derived here. -/
theorem spectrum {I J : Type*} [DecidableEq I] [Fintype J] (U X : J → Finset I) (b : J → ℕ)
    (sub : ∀ j, X j ⊆ U j) (cap : ∀ j, b j ≤ (U j).card) (d : ℕ) :
    let lo := fun j ↦ b j-(U j\X j).card; let hi := fun j ↦ min (X j).card (b j)
    (∃ Y : J → Finset I,(∀ j,Y j⊆U j ∧ (Y j).card=b j) ∧ (∑ j,mismatch (X j) (Y j))=d) ↔
      ∃ t : ℕ,(∑ j,lo j) ≤ t ∧ t ≤ (∑ j,hi j) ∧ d+2*t=(∑ j,((X j).card+b j)) := by
  classical
  intro lo hi
  have balance (A B : Finset I) : mismatch A B+2*(A∩B).card=A.card+B.card := by
    have a := card_sdiff_add_card_inter A B; have b := card_sdiff_add_card_inter B A
    rw [inter_comm] at b; dsimp [mismatch]; omega
  constructor
  · rintro ⟨Y,bounds,rfl⟩; let r := fun j ↦ (X j∩Y j).card
    have bound j : lo j ≤ r j ∧ r j ≤ hi j := by
      have h := card_sdiff_add_card_inter (Y j) (X j); rw [inter_comm,(bounds j).2] at h
      have inc : Y j \ X j ⊆ U j \ X j := fun _ h ↦
        mem_sdiff.mpr ⟨(bounds j).1 (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
      have sz := card_le_card inc
      dsimp [r,lo,hi]; refine ⟨by omega,le_min (card_le_card inter_subset_left) ?_⟩
      rw [← (bounds j).2]; exact card_le_card inter_subset_right
    refine ⟨∑ j,r j,sum_le_sum (fun j _ ↦ (bound j).1),sum_le_sum (fun j _ ↦ (bound j).2),?_⟩
    rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro j _
    rw [← (bounds j).2]; exact balance ..
  · rintro ⟨t,tl,th,dt⟩
    have valid j : lo j ≤ hi j := by
      have e := card_sdiff_of_subset (sub j); dsimp [lo,hi]; have c := cap j; omega
    obtain ⟨r,bounds,sz⟩ := fill univ lo hi (fun j _ ↦ valid j) t tl th
    have make j : ∃ T ⊆ U j,T.card=b j ∧ (X j∩T).card=r j := by
      obtain ⟨l,h⟩ := bounds j (mem_univ _); dsimp [hi] at h; obtain ⟨hx,hb⟩ := le_min_iff.mp h
      obtain ⟨A,ax,ar⟩ := exists_subset_card_eq hx
      obtain ⟨B,bu,br⟩ := exists_subset_card_eq (s := U j\X j)
        (by dsimp [lo] at l; omega : b j-r j ≤ _)
      have dis : Disjoint A B :=
        disjoint_left.mpr (fun i ha hb' ↦ (mem_sdiff.mp (bu hb')).2 (ax ha))
      have eq : X j∩(A∪B)=A := by
        ext i; simp only [mem_inter,mem_union]; constructor
        · rintro ⟨x,ha|hb'⟩
          · exact ha
          · exact ((mem_sdiff.mp (bu hb')).2 x).elim
        · exact fun ha ↦ ⟨ax ha,Or.inl ha⟩
      exact ⟨A∪B,union_subset (ax.trans (sub j)) (bu.trans sdiff_subset),
        by rw [card_union_of_disjoint dis,ar,br]; omega,by rw [eq,ar]⟩
    choose Y subY cardY overlap using make
    refine ⟨Y,fun j ↦ ⟨subY j,cardY j⟩,?_⟩
    have tot := sum_congr (s₁ := univ) rfl (fun j _ ↦ balance (X j) (Y j))
    simp_rw [cardY,overlap,sum_add_distrib,← mul_sum,sz] at tot; rw [sum_add_distrib] at dt; omega

end MathlibExt.InformationTheory.BlockShuffleHammingSpectrum
