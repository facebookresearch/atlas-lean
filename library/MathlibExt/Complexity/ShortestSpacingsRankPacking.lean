/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Joint leave-one-out coverage by short spacings is priced by touched gaps, not ranks.**
Start with $n+2$ distinct points, delete each prescribed interior rank separately,
and take the $\min(k,n)$ shortest remaining gaps.
A tie may or may not favor the gap now containing the deleted point. For a prescribed
set of deleted ranks, simultaneous coverage is possible exactly when their flanking
gaps occupy at most $k+1$ original positions. If possible, one set of spacings works
even against every tie choice. This is a support criterion for the joint coverage
pattern, not an assumption of independent deletions.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite probability sampling. The
leave-one-out rank criterion for short spacings is proved here. -/
theorem shortest_spacings_rank_packing (n k : ℕ) (S : Finset (Fin n)) :
    let U := S.image Fin.castSucc ∪ S.image Fin.succ
    let other := fun (i : Fin n) => (univ : Finset (Fin (n+1))).erase i.castSucc |>.erase i.succ
    let possible := fun (tie : Bool) => ∃ g : Fin (n+1) → ℝ,(∀ j,0<g j) ∧ ∀ i∈S,
      ((other i).filter fun j => if tie then g j≤g i.castSucc+g i.succ
        else g j<g i.castSucc+g i.succ).card<k
    (possible false ↔ U.card≤k+1) ∧ (possible true ↔ U.card≤k+1) := by
  classical
  intro U other possible
  have touch i (hi : i∈S) : i.castSucc∈U ∧ i.succ∈U :=
    ⟨mem_union_left _ (mem_image_of_mem _ hi),mem_union_right _ (mem_image_of_mem _ hi)⟩
  have diff (i : Fin n) : i.castSucc≠i.succ := by intro h; have := congrArg Fin.val h; simp at this
  have count i (hi : i∈S) : ((U.erase i.castSucc).erase i.succ).card+2=U.card := by
    have m := touch i hi; rw [card_erase_of_mem (mem_erase.mpr ⟨(diff i).symm,m.2⟩),
      card_erase_of_mem m.1]; have two : 1<(U.card) := one_lt_card.mpr ⟨_,m.1,_,m.2,diff i⟩; omega
  have necessary : possible false → U.card≤k+1 := by
    rintro ⟨g,pos,cov⟩; rcases S.eq_empty_or_nonempty with h|nh
    · simp [U,h]
    obtain ⟨i,hi,largest⟩ := S.exists_max_image (fun j => g j.castSucc+g j.succ) nh
    have sub : (U.erase i.castSucc).erase i.succ ⊆
        (other i).filter fun j => g j<g i.castSucc+g i.succ := by
      intro j mem; obtain ⟨ne2,mem⟩ := mem_erase.mp mem; obtain ⟨ne1,mem⟩ := mem_erase.mp mem
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne2,mem_erase.mpr ⟨ne1,mem_univ _⟩⟩,?_⟩
      rcases mem_union.mp mem with l|r
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp l; linarith only [largest v hv,pos v.succ]
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp r; linarith only [largest v hv,pos v.castSucc]
    have card := card_le_card sub; have bound := cov i hi
    simp only [Bool.false_eq_true,ite_false] at bound
    have exactSize := count i hi; omega
  have enough (h : U.card≤k+1) : possible true := by
    let g := fun j : Fin (n+1) => if j∈U then (1:ℝ) else 3
    refine ⟨g,fun j => by dsimp [g]; split <;> norm_num,?_⟩; intro i hi
    have m := touch i hi; have sub : ((other i).filter fun j => g j≤g i.castSucc+g i.succ) ⊆
        (U.erase i.castSucc).erase i.succ := by
      intro j hj; obtain ⟨oth,le⟩ := mem_filter.mp hj; obtain ⟨n2,o⟩ := mem_erase.mp oth
      refine mem_erase.mpr ⟨n2,mem_erase.mpr ⟨(mem_erase.mp o).1,?_⟩⟩
      by_contra no; norm_num [g,no,m.1,m.2] at le
    have ce := card_le_card sub; have cs := count i hi; simp only [ite_true]; omega
  have weak : possible true → possible false := by
    rintro ⟨g,pg,c⟩; refine ⟨g,pg,?_⟩; intro i hi; have z := c i hi
    simp only [ite_true] at z; simp only [Bool.false_eq_true,ite_false]
    apply lt_of_le_of_lt (card_le_card _) z
    intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.le⟩
  exact ⟨⟨necessary,weak ∘ enough⟩,⟨necessary ∘ weak,enough⟩⟩

end MathlibExt.Probability
