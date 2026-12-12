/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Common constant-weight erasure completions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines fixed-length words and Hamming decoding.
The erasure reports and their constant-weight intersections are studied here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedWeightErasureConsensus
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Words compatible with two erasure transcripts.** Represent a binary word by
its one positions. Each transcript specifies a set forced to one and a set forced to
zero; positions outside both sets are erased. Only words of the prescribed weight remain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines words and aligned Hamming decoding. The
two-erasure observation model here is specified separately. -/
def common (a b c d : Finset I) (k : ℕ) :=
  (univ.powersetCard k).filter (fun S ↦ a ⊆ S ∧ Disjoint b S ∧ c ⊆ S ∧ Disjoint d S)

/-- **The full common list and its uniqueness criterion.** For a finite binary
coordinate set, pool the required one positions into $U$ and required zero positions
into $V$. If they intersect, or the requested weight is smaller than $|U|$, there are
no candidates. Otherwise the exact number is the binomial count for choosing the
residual weight from the still free coordinates. There is exactly one surviving word
precisely when the observations agree and the requested weight equals the forced-one
count or the number of positions not forced to zero. This includes empty and full words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. The source defines aligned Hamming distance and
decoding. The intersection of fixed-weight erasure lists and its uniqueness cases are proved
here. -/
theorem consensus (a b c d : Finset I) (k : ℕ) :
    let U := a ∪ c; let V := b ∪ d; let F := (U ∪ V)ᶜ
    let L := common a b c d k
    L.card=(if Disjoint U V ∧ U.card≤k then F.card.choose (k-U.card) else 0) ∧
      (L.card=1 ↔ Disjoint U V ∧ (k=U.card ∨ k=(Vᶜ).card)) := by
  classical
  intro U V F L
  have mem (S : Finset I) : S ∈ L ↔ S.card=k ∧ U ⊆ S ∧ S ⊆ Vᶜ := by
    simp only [L,common,mem_filter,mem_powersetCard,subset_univ,true_and,U,V,union_subset_iff,
      disjoint_left]; constructor
    · rintro ⟨sz,aa,bb,cc,dd⟩; refine ⟨sz,⟨aa,cc⟩,?_⟩
      intro i hi; simp only [mem_compl,mem_union,not_or]; exact ⟨fun h ↦ bb h hi,fun h ↦ dd h hi⟩
    · rintro ⟨sz,⟨aa,cc⟩,zeros⟩; refine ⟨sz,aa,?_,cc,?_⟩ <;>
        intro i hi hs <;> have zz := mem_compl.mp (zeros hs) <;> simp_all
  have formula : L.card=if Disjoint U V ∧ U.card≤k then F.card.choose (k-U.card) else 0 := by
    by_cases h : Disjoint U V ∧ U.card≤k
    · rw [ite_eq_left h]; have e : L=((Vᶜ).powersetCard k).filter (U ⊆ ·) := by
        ext S; simp only [mem,mem_filter,mem_powersetCard]; tauto
      have sub : U ⊆ Vᶜ := fun i hi ↦ mem_compl.mpr (disjoint_left.mp h.1 hi)
      rw [e,card_filter_powersetCard_subset U Vᶜ k sub h.2]
      have sets : F=Vᶜ \ U := by ext; simp [F]; tauto
      rw [sets,card_sdiff_of_subset sub]
    · rw [ite_eq_right h]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro S hs; obtain ⟨sz,ones,zeros⟩ := (mem S).mp hs
      apply h
      refine ⟨disjoint_left.mpr (fun i hi hv ↦ (mem_compl.mp (zeros (ones hi))) hv),?_⟩
      exact sz ▸ card_le_card ones
  refine ⟨formula,?_⟩; rw [formula]; by_cases dj : Disjoint U V
  · have sub : U ⊆ Vᶜ := fun i hi ↦ mem_compl.mpr (disjoint_left.mp dj hi)
    have eq : U ∪ F=Vᶜ := by ext i; simp [F]; by_cases hi : i ∈ U <;> simp_all [disjoint_left]
    have sep : Disjoint U F := by
      apply disjoint_left.mpr; intro i hi hf; exact (mem_compl.mp hf) (mem_union_left _ hi)
    have sz := card_union_of_disjoint sep; rw [eq] at sz
    by_cases fit : U.card ≤ k
    · simp only [dj,fit,true_and,ite_true,Nat.choose_eq_one_iff]; omega
    · rw [ite_eq_right (fun h ↦ fit h.2)]; constructor
      · intro impossible; contradiction
      · rintro ⟨_,h|h⟩ <;> omega
  · simp [dj]


/-- **Which additional probes distinguish every compatible word?** After two consistent
binary erasure reports on a finite coordinate set, let $U$ be the forced ones and $F$ the
still free coordinates. Suppose the word has exactly $t$ ones in $F$, where $0<t<|F|$.
Reading a fixed set of coordinates distinguishes all compatible words exactly when at
most one free coordinate goes unread. Reads of already fixed coordinates are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan defines decoding for Hamming errors.
The separating-probe criterion for two erasure reports at fixed weight is proved here. -/
theorem separates (a b c d Q : Finset I) (t : ℕ) :
    let U := a ∪ c; let V := b ∪ d; let F := (U ∪ V)ᶜ
    let L := common a b c d (U.card+t)
    Disjoint U V → 0<t → t<F.card →
      ((∀ S ∈ L,∀ T ∈ L,S ∩ Q=T ∩ Q → S=T) ↔ (F \ Q).card ≤ 1) := by
  classical
  intro U V F L dj positive interior
  have memL S : S ∈ L ↔ S.card=U.card+t ∧ U ⊆ S ∧ Disjoint V S := by
    simp only [L,common,mem_filter,mem_powersetCard,subset_univ,true_and,U,V,union_subset_iff,
      disjoint_union_left]; tauto
  have inF {x} (hU : x ∉ U) (hV : x ∉ V) : x ∈ F := by
    exact mem_compl.mpr (fun h ↦ (mem_union.mp h).elim hU hV)
  have make {D : Finset I} (sub : D ⊆ F) (size : D.card=t) : U ∪ D ∈ L := by
    have free {x} (hx : x ∈ D) := mem_compl.mp (sub hx)
    have sep : Disjoint U D := disjoint_left.mpr (fun _ hu hd ↦ free hd (mem_union_left _ hu))
    refine (memL _).mpr ⟨by rw [card_union_of_disjoint sep,size],subset_union_left,?_⟩
    apply disjoint_left.mpr; intro x hv hx
    exact (mem_union.mp hx).elim (fun hu ↦ disjoint_left.mp dj hu hv)
      (fun hd ↦ free hd (mem_union_right _ hv))
  constructor
  · intro resolves; by_contra! many
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    obtain ⟨fi,qi⟩ := mem_sdiff.mp hi; obtain ⟨fj,qj⟩ := mem_sdiff.mp hj
    let P := (F.erase i).erase j
    have size : P.card=F.card-2 := by
      dsimp [P]; rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,fj⟩),card_erase_of_mem fi]; omega
    obtain ⟨D,subD,sz⟩ := exists_subset_card_eq (show t-1 ≤ P.card by omega)
    have ok {x} (hx : x ∈ D) := mem_erase.mp (subD hx)
    have ij {x} (hx : x ∈ D) := mem_erase.mp (ok hx).2
    have ind : i ∉ D := fun h ↦ (ij h).1 rfl
    have jnd : j ∉ D := fun h ↦ (ok h).1 rfl
    have inc : D ⊆ F := fun _ hx ↦ (ij hx).2
    have si := make (insert_subset fi inc) (show (insert i D).card=t by
      rw [card_insert_of_notMem ind,sz]; omega)
    have sj := make (insert_subset fj inc) (show (insert j D).card=t by
      rw [card_insert_of_notMem jnd,sz]; omega)
    have eq := resolves _ si _ sj (by ext x; simp only [mem_inter,mem_union,mem_insert]; grind)
    have hit : i ∈ U ∪ insert j D := eq ▸ mem_union_right _ (mem_insert_self ..)
    exact (mem_union.mp hit).elim (fun hu ↦ (mem_compl.mp fi) (mem_union_left _ hu))
      (fun h ↦ (mem_insert.mp h).elim ne ind)
  · intro small S hs T ht same; obtain ⟨slen,su,sv⟩ := (memL _).mp hs
    obtain ⟨tlen,tu,tv⟩ := (memL _).mp ht; by_contra nt
    have ab : ¬S ⊆ T := fun h ↦ nt (eq_of_subset_of_card_le h (by omega))
    have ba : ¬T ⊆ S := fun h ↦ nt (eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨i,si,ti⟩ := not_subset.mp ab; obtain ⟨j,tj,sj⟩ := not_subset.mp ba
    have fi := inF (fun hu ↦ ti (tu hu)) (fun hv ↦ disjoint_left.mp sv hv si)
    have fj := inF (fun hu ↦ sj (su hu)) (fun hv ↦ disjoint_left.mp tv hv tj)
    have qi : i ∉ Q := fun q ↦ ti (mem_inter.mp (same ▸ mem_inter.mpr ⟨si,q⟩)).1
    have qj : j ∉ Q := fun q ↦ sj (mem_inter.mp (same.symm ▸ mem_inter.mpr ⟨tj,q⟩)).1
    have many := one_lt_card.mpr ⟨i,mem_sdiff.mpr ⟨fi,qi⟩,j,mem_sdiff.mpr ⟨fj,qj⟩,
      fun eq ↦ ti (eq ▸ tj)⟩
    omega

end MathlibExt.InformationTheory.FixedWeightErasureConsensus
