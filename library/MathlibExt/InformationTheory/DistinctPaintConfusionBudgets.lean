/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Confusion under distinct fixed overwrite symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, substitutions and decoding ambiguity, pp. 132–134. Vadhan defines ordinary Hamming
corruption and unique decoding. The two fixed-symbol channels and their separate-budget confusion
test are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DistinctPaintConfusionBudgets
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq A]

/-- **Single-paint admissibility.** A report differs from the input at no more than
the specified number of coordinates. Every changed coordinate is set to the prescribed
paint symbol. Rewriting an already equal symbol spends no effective substitution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, substitutions and decoding ambiguity, pp. 132–134. Vadhan defines Hamming substitutions.
Here all changes from one candidate share the same replacement symbol. -/
def fits (a : A) (e : ℕ) (x z : I → A) := #{i | z i≠x i}≤e ∧ ∀ i,z i≠x i → z i=a

/-- **Exact confusion test for different paint symbols.** For two candidate words
and distinct paints $a,b$, consider their disagreement sites. Each such site must have
left input $b$ or right input $a$. Sites lacking the first option force a left edit;
sites lacking the second force a right edit. Confusion occurs exactly when coverage
holds, each forced count fits its own budget, and the total count fits the sum of the
budgets. The two edits cannot be spent simultaneously at any one disagreement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, substitutions and decoding ambiguity, pp. 132–134. Vadhan relates unrestricted substitution
balls to decoding ambiguity. The distinct-paint, separate-budget criterion is proved here. -/
theorem confuse (x y : I → A) (a b : A) (different : a ≠ b) (e f : ℕ) :
    let D := univ.filter (fun i ↦ x i≠y i)
    let L := D.filter (fun i ↦ x i≠b); let R := D.filter (fun i ↦ y i≠a)
    (∃ z,fits a e x z ∧ fits b f y z) ↔
      (∀ i ∈ D,x i=b ∨ y i=a) ∧ L.card≤e ∧ R.card≤f ∧ D.card≤e+f := by
  classical
  intro D L R
  constructor
  · rintro ⟨z,⟨le,lp⟩,⟨ri,rp⟩⟩
    let X := univ.filter (fun i ↦ z i≠x i); let Y := univ.filter (fun i ↦ z i≠y i)
    have side i : z i=x i ∨ z i=y i := by
      by_contra! neg; exact different ((lp i neg.1).symm.trans (rp i neg.2))
    have cover i (hi : i ∈ D) : x i=b ∨ y i=a := by
      have ne := (mem_filter.mp hi).2; rcases side i with h|h
      · exact Or.inl (h.symm.trans (rp i (h ▸ ne)))
      · exact Or.inr (h.symm.trans (lp i (h ▸ Ne.symm ne)))
    have left : L ⊆ X := by
      intro i hi; have data := mem_filter.mp hi; apply mem_filter.mpr
      exact ⟨mem_univ _,fun h ↦ data.2 (h.symm.trans (rp i (h ▸ (mem_filter.mp data.1).2)))⟩
    have right : R ⊆ Y := by
      intro i hi; have data := mem_filter.mp hi; apply mem_filter.mpr
      exact ⟨mem_univ _,fun h ↦
        data.2 (h.symm.trans (lp i (h ▸ Ne.symm (mem_filter.mp data.1).2)))⟩
    have dsub : D ⊆ X ∪ Y := by
      intro i hi; by_cases h : z i=x i
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h ▸ (mem_filter.mp hi).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ⟨cover,(card_le_card left).trans le,(card_le_card right).trans ri,by
      have z := (card_le_card dsub).trans (card_union_le ..)
      change X.card≤e at le; change Y.card≤f at ri; omega⟩
  · rintro ⟨cover,le,ri,total⟩
    have lr : Disjoint L R := disjoint_left.mpr (fun i l r ↦ (cover i (mem_filter.mp l).1).elim
      (mem_filter.mp l).2 (mem_filter.mp r).2)
    let F := D \ (L ∪ R)
    have sub : L ∪ R ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
    have size : F.card+L.card+R.card=D.card := by
      have h := card_sdiff_add_card_eq_card sub; rw [card_union_of_disjoint lr] at h
      change F.card+(L.card+R.card)=D.card at h; omega
    obtain ⟨T,tF,tlen⟩ := exists_subset_card_eq (s := F) (show D.card-f-L.card≤F.card by omega)
    let S := L ∪ T
    have dis : Disjoint L T := disjoint_left.mpr
      (fun i hl ht ↦ (mem_sdiff.mp (tF ht)).2 (mem_union_left _ hl))
    have sD : S ⊆ D := union_subset (filter_subset ..) (tF.trans sdiff_subset)
    have sc : S.card=L.card+T.card := card_union_of_disjoint dis
    let z := fun i ↦ if i ∈ S then y i else x i
    have xc : univ.filter (fun i ↦ z i≠x i)=S := by
      ext i; by_cases hit : i ∈ S
      · simp [z,hit,Ne.symm (mem_filter.mp (sD hit)).2]
      · simp [z,hit]
    have yc : univ.filter (fun i ↦ z i≠y i)=D \ S := by
      ext i; by_cases hit : i ∈ S <;> simp [z,D,hit]
    refine ⟨z,⟨by rw [xc]; omega,?_⟩,⟨by rw [yc,card_sdiff_of_subset sD]; omega,?_⟩⟩
    · intro i ne; have hit : i ∈ S := by by_contra h; simp [z,h] at ne
      rw [show z i=y i by simp [z,hit]]; by_contra bad
      have r : i ∈ R := mem_filter.mpr ⟨sD hit,bad⟩
      rcases mem_union.mp hit with l|t
      · exact disjoint_left.mp lr l r
      · exact (mem_sdiff.mp (tF t)).2 (mem_union_right _ r)
    · intro i ne; have h : i ∉ S := fun hit ↦ ne (by simp [z,hit])
      rw [show z i=x i by simp [z,h]]; by_contra bad
      have xy : x i≠y i := by simpa [z,h] using ne
      exact h (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,xy⟩,bad⟩))

end MathlibExt.InformationTheory.DistinctPaintConfusionBudgets
