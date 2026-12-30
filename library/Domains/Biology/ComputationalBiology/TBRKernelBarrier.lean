/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPendant
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A pendant chain as a barrier

Suppose a triple forms one pendant subtree of the first tree and a chain of the second.
In the second tree we can isolate the side next to the cherry end: no part of an optimal
forest needs to cross the boundary of this side.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {x a b c : X} {e : Y ↪ X}
  {S C R : Finset X} {P : Finset (Finset X)}

def Across (S B : Finset X) : Prop := (B ∩ S).Nonempty ∧ ¬ B ⊆ S

theorem Separates.not_across {A B : Finset X} (h : Separates T A B) (hs : S ∈ edgeSplits T)
    (ha : Across S A) (hb : Across S B) : False := by
  obtain ⟨D, hd, hi, ho⟩ := h
  obtain ⟨p, hp⟩ := ha.1
  obtain ⟨r, hr⟩ := hb.1
  obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp ha.2
  obtain ⟨s, ht, ht'⟩ := Finset.not_subset.mp hb.2
  rw [Finset.mem_inter] at hp hr
  exact not_four hd hs (hi hp.1) hp.2 (hi hq) hq' (Finset.mem_compl.mp (ho hr.1)) hr.2
    (Finset.mem_compl.mp (ho ht)) ht'

def meeting (P : Finset (Finset X)) (S : Finset X) : Finset (Finset X) :=
  P.filter fun A => (A ∩ S).Nonempty

def trims (P : Finset (Finset X)) (S : Finset X) : Finset (Finset X) :=
  (meeting P S).image fun A => A ∩ S

omit [Fintype X] in
theorem mem_trims {A : Finset X} : A ∈ trims P S ↔
    ∃ B ∈ P, (B ∩ S).Nonempty ∧ B ∩ S = A := by
  simp only [trims, meeting, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem cut_count (hp : IsForestFamilyOff T T' x P) (hS : S ∈ edgeSplits T')
    (hSC : Disjoint S C) (hRC : Disjoint R C) (hRS : Disjoint R S)
    {B : Finset X} (hb : B ∈ P) (hcr : Across S B)
    (hcnt : (if (B ∩ R).Nonempty then 2 else 1) ≤ (P.filter (· ⊆ C)).card) :
    (insert C (trims P S ∪ trims P R)).card ≤ P.card := by
  classical
  have both : ∀ A ∈ meeting P S ∩ meeting P R, A = B := by
    intro A ha
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp ha
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hl
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_inter] at hr
    by_contra hne
    exact (hp.sep A ha B hb hne).2.not_across hS ⟨hs,
      fun h => Finset.disjoint_left.mp hRS hr.2 (h hr.1)⟩ hcr
  have hi : (meeting P S ∩ meeting P R).card + 1 ≤ (P.filter (· ⊆ C)).card := by
    by_cases h : (B ∩ R).Nonempty
    · have := Finset.card_le_one.mpr fun A ha D hd => (both A ha).trans (both D hd).symm
      simp only [h, ↓reduceIte] at hcnt
      omega
    · have he : meeting P S ∩ meeting P R = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun A ha => h ?_
        rw [← both A ha]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      simpa [he, h] using hcnt
  have mono : ∀ {L}, Disjoint L C → meeting P L ⊆ P.filter (fun A => ¬ A ⊆ C) := by
    intro L hl A ha
    obtain ⟨ha, z, hz⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_inter] at hz
    exact Finset.mem_filter.mpr ⟨ha, fun h => Finset.disjoint_left.mp hl hz.2 (h hz.1)⟩
  have hu := Finset.card_le_card (Finset.union_subset (mono hSC) (mono hRC))
  have he := Finset.card_union_add_card_inter (meeting P S) (meeting P R)
  have hf := Finset.card_filter_add_card_filter_not (s := P) (· ⊆ C)
  have hs : (trims P S).card ≤ (meeting P S).card := Finset.card_image_le
  have hr : (trims P R).card ≤ (meeting P R).card := Finset.card_image_le
  have ht := Finset.card_union_le (trims P S) (trims P R)
  have hn := Finset.card_insert_le C (trims P S ∪ trims P R)
  omega

theorem cut_family_of_sep (hp : IsForestFamilyOff T T' x P) (hS : ChainCond T' S)
    (hR : ChainCond T' R) (hC : C.Nonempty) (hag : PairsAgree T T' C)
    (hSC : Disjoint S C) (hRC : Disjoint R C) (hRS : Disjoint R S)
    (hcov : ∀ z, z ≠ x → z ∉ C → z ∈ S ∨ z ∈ R) (hx : x ∉ C)
    (havoid : ∀ B ∈ P, ∀ A : Finset X, A.Nonempty → A ⊆ B → Disjoint A C → Separates T A C) :
    IsForestFamilyOff T T' x (insert C (trims P S ∪ trims P R)) ∧
    ∀ A ∈ insert C (trims P S ∪ trims P R), ¬ Across S A := by
  classical
  let Q := insert C (trims P S ∪ trims P R)
  have mem : ∀ {A}, A ∈ Q → A = C ∨
      ∃ B ∈ P, A.Nonempty ∧ A ⊆ B ∧ (A = B ∩ S ∨ A = B ∩ R) := by
    intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact Or.inl rfl
    right
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨B, hb, hn, rfl⟩ := mem_trims.mp ht
      exact ⟨B, hb, hn, Finset.inter_subset_left, Or.inl rfl⟩
    · obtain ⟨B, hb, hn, rfl⟩ := mem_trims.mp ht
      exact ⟨B, hb, hn, Finset.inter_subset_left, Or.inr rfl⟩
  have sides : ∀ {A B : Finset X}, A = B ∩ S ∨ A = B ∩ R → A ⊆ S ∨ A ⊆ R := by
    rintro _ _ (rfl | rfl)
    · exact Or.inl Finset.inter_subset_right
    · exact Or.inr Finset.inter_subset_right
  have sepC : ∀ {A B : Finset X}, B ∈ P → A ⊆ B → A.Nonempty → A ⊆ S ∨ A ⊆ R →
      Separates T A C ∧ Separates T' A C := by
    intro A B hb hsub hn hs
    have hdis : Disjoint A C := hs.elim hSC.mono_left hRC.mono_left
    refine ⟨havoid B hb A hn hsub hdis, ?_⟩
    rcases hs with hs | hs
    · have hc : C ⊆ Sᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hSC hz)
      exact ⟨S, hS (hn.mono hs) (hC.mono hc), hs, hc⟩
    · have hc : C ⊆ Rᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_right.mp hRC hz)
      exact ⟨R, hR (hn.mono hs) (hC.mono hc), hs, hc⟩
  have sepLR : ∀ {B : Finset X}, B ∈ P → (B ∩ S).Nonempty → (B ∩ R).Nonempty →
      Separates T (B ∩ S) (B ∩ R) ∧ Separates T' (B ∩ S) (B ∩ R) := by
    intro B hb hn hn'
    have hs : Separates T' (B ∩ S) (B ∩ R) :=
      ⟨S, hS (hn.mono Finset.inter_subset_right) (hC.mono (fun _ hz =>
        Finset.mem_compl.mpr (Finset.disjoint_right.mp hSC hz))), Finset.inter_subset_right,
        fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hRS (Finset.mem_inter.mp hz).2)⟩
    exact ⟨separates_of_agree (hp.agree B hb) Finset.inter_subset_left Finset.inter_subset_left
      (hRS.symm.mono Finset.inter_subset_right Finset.inter_subset_right) hn hn' hs, hs⟩
  have sep : ∀ A ∈ Q, ∀ D ∈ Q, A ≠ D → Separates T A D ∧ Separates T' A D := by
    intro A ha D hd hne
    rcases mem ha with rfl | ⟨B, hb, hn, hs, he⟩ <;>
      rcases mem hd with rfl | ⟨E, hg, hm, ht, hf⟩
    · exact (hne rfl).elim
    · have h := sepC hg ht hm (sides hf)
      exact ⟨h.1.symm, h.2.symm⟩
    · exact sepC hb hs hn (sides he)
    · by_cases heq : B = E
      · subst E
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact (hne rfl).elim
        · exact sepLR hb hn hm
        · have h := sepLR hb hm hn
          exact ⟨h.1.symm, h.2.symm⟩
        · exact (hne rfl).elim
      · have h := hp.sep B hb E hg heq
        exact ⟨h.1.mono hs ht, h.2.mono hs ht⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, sep⟩, ?_⟩
  · intro A ha D hd hne
    obtain ⟨_, _, h, h'⟩ := (sep A ha D hd hne).1
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.mem_compl.mp (h' h₂) (h h₁)
  · intro z hz
    by_cases hc : z ∈ C
    · exact ⟨C, Finset.mem_insert_self _ _, hc⟩
    obtain ⟨A, ha, hm⟩ := hp.cover z hz
    rcases hcov z hz hc with hl | hr
    · have hm' := Finset.mem_inter.mpr ⟨hm, hl⟩
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_left _
        (mem_trims.mpr ⟨A, ha, ⟨z, hm'⟩, rfl⟩)), hm'⟩
    · have hm' := Finset.mem_inter.mpr ⟨hm, hr⟩
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_trims.mpr ⟨A, ha, ⟨z, hm'⟩, rfl⟩)), hm'⟩
  · intro A ha
    rcases mem ha with rfl | ⟨B, hb, -, hs, -⟩
    · exact hx
    · exact fun h => hp.notMem B hb (hs h)
  · intro A ha
    rcases mem ha with rfl | ⟨_, _, hn, -⟩
    · exact hC
    · exact hn
  · intro A ha
    rcases mem ha with rfl | ⟨B, hb, -, hs, -⟩
    · exact hag
    · exact (hp.agree B hb).mono hs
  · rintro A ha ⟨⟨z, hz⟩, hn⟩
    rw [Finset.mem_inter] at hz
    rcases mem ha with rfl | ⟨B, -, -, -, h⟩
    · exact Finset.disjoint_left.mp hSC hz.2 hz.1
    exact (sides h).elim hn fun hr => Finset.disjoint_left.mp hRS (hr hz.1) hz.2

theorem cut_family (hp : IsForestFamilyOff T T' x P) (hS : S ∈ edgeSplits T')
    (hR : ChainCond T' R) (hC : C ∈ edgeSplits T) (hag : PairsAgree T T' C)
    (hSC : Disjoint S C) (hRC : Disjoint R C) (hRS : Disjoint R S)
    (hcov : ∀ z, z ∉ C → z ∈ S ∨ z ∈ R) (hx : x ∉ C) :
    IsForestFamilyOff T T' x (insert C (trims P S ∪ trims P R)) ∧
    ∀ A ∈ insert C (trims P S ∪ trims P R), ¬ Across S A := by
  refine cut_family_of_sep hp (fun _ _ => hS) hR (nonempty_of_mem_edgeSplits hC) hag
    hSC hRC hRS (fun z _ => hcov z) hx ?_
  intro B _ A _ _ hd
  exact (show Separates T C A from ⟨C, hC, le_rfl, fun _ hz =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hz)⟩).symm

structure Barrier (T T' : UnrootedBinaryTree X) (S : Finset X) (a b c : X) : Prop where
  na : a ∉ S
  nb : b ∉ insert a S
  nc : c ∉ insert b (insert a S)
  pair : {b, a} ∈ edgeSplits T
  triple : {c, b, a} ∈ edgeSplits T
  side : S ∈ edgeSplits T'
  one : insert a S ∈ edgeSplits T'
  two : insert b (insert a S) ∈ edgeSplits T'
  three : ChainCond T' (insert c (insert b (insert a S)))

theorem Barrier.disjoint (h : Barrier T T' S a b c) : Disjoint S {c, b, a} := by
  refine Finset.disjoint_right.mpr fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact fun he => h.nc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  · exact fun he => h.nb (Finset.mem_insert_of_mem he)
  · exact h.na

/- A part crossing the near boundary forces a part wholly inside the barrier. If it
crosses the far boundary as well, there are at least two such parts. -/
theorem Barrier.budget (h : Barrier T T' S a b c) {B : Finset X}
    (hcov : ∀ z ∈ ({c, b, a} : Finset X), ∃ D ∈ P, z ∈ D)
    (hsep : ∀ D ∈ P, D ≠ B → Separates T D B ∧ Separates T' D B)
    (hag : PairsAgree T T' B) (hcr : Across S B) :
    (if (B ∩ (insert c (insert b (insert a S)))ᶜ).Nonempty then 2 else 1) ≤
      (P.filter (· ⊆ ({c, b, a} : Finset X))).card := by
  classical
  let C : Finset X := {c, b, a}
  let R := (insert c (insert b (insert a S)))ᶜ
  obtain ⟨u, hu⟩ := hcr.1
  rw [Finset.mem_inter] at hu
  have huC : u ∉ C := Finset.disjoint_left.mp h.disjoint hu.2
  have hu₁ : u ∈ insert a S := Finset.mem_insert_of_mem hu.2
  have hu₂ : u ∈ insert b (insert a S) := Finset.mem_insert_of_mem hu₁
  have ha : a ∈ C := by simp [C]
  have hb : b ∈ C := by simp [C]
  have hc : c ∈ C := by simp [C]
  have hba : b ≠ a := fun e => h.nb (by simp [e])
  have hca : c ∉ insert a S := fun e => h.nc (Finset.mem_insert_of_mem e)
  have hcb : c ≠ b := fun e => h.nc (by simp [e])
  have hca' : c ≠ a := fun e => hca (by simp [e])
  have h₁ : a ∈ insert a S := Finset.mem_insert_self _ _
  have h₂ : b ∈ insert b (insert a S) := Finset.mem_insert_self _ _
  change (if (B ∩ R).Nonempty then 2 else 1) ≤ (P.filter (· ⊆ C)).card
  split_ifs with hR
  · obtain ⟨v, hv⟩ := hR
    rw [Finset.mem_inter, Finset.mem_compl] at hv
    have hv₂ : v ∉ insert b (insert a S) := fun e => hv.2 (Finset.mem_insert_of_mem e)
    have hv₁ : v ∉ insert a S := fun e => hv₂ (Finset.mem_insert_of_mem e)
    have hvC : v ∉ C := fun e => hv.2 (by simp [C] at e; simp; tauto)
    have one : ∀ {z : X} {D : Finset X}, z ∈ C → D ∈ edgeSplits T' →
        ChainCond T' (insert z D) → z ∉ D → u ∈ D → v ∉ insert z D → z ∉ B →
        {z} ∈ P.filter (· ⊆ C) := by
      intro z D hz hd hi hn hud hvd hzB
      obtain ⟨E, he, hze⟩ := hcov z hz
      have hne : E ≠ B := fun e => hzB (e ▸ hze)
      have hsub := between_part (hsep E he hne).2 (P₀ := D) (fun _ _ => hd) hi
        (Finset.subset_insert _ _) (fun _ hm hnm => (Finset.mem_insert.mp hm).resolve_right hnm)
        hn (Finset.mem_insert_self _ _) hze hu.1 hud hv.1 hvd
      exact Finset.mem_filter.mpr ⟨(Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr hze)) ▸ he, Finset.singleton_subset_iff.mpr hz⟩
    have sa := one ha h.side (fun _ _ => h.one) h.na hu.2 hv₁
    have sb := one hb h.one (fun _ _ => h.two) h.nb hu₁ hv₂
    have sc := one hc h.two h.three h.nc hu₂ hv.2
    by_cases hA : a ∈ B
    · have hB : b ∉ B := fun he => hag.not_four h.triple h.one ha h₁ hb h.nb huC hu₁ hvC
        hv₁ hA he hu.1 hv.1
      have hC : c ∉ B := fun he => hag.not_four h.triple h.one ha h₁ hc hca huC hu₁ hvC
        hv₁ hA he hu.1 hv.1
      exact Finset.one_lt_card_iff.mpr
        ⟨_, _, sc hC, sb hB, fun e => hcb (Finset.singleton_inj.mp e)⟩
    by_cases hB : b ∈ B
    · have hC : c ∉ B := fun he => hag.not_four h.triple h.two hb h₂ hc h.nc huC hu₂ hvC
        hv₂ hB he hu.1 hv.1
      exact Finset.one_lt_card_iff.mpr
        ⟨_, _, sc hC, sa hA, fun e => hca' (Finset.singleton_inj.mp e)⟩
    exact Finset.one_lt_card_iff.mpr ⟨_, _, sb hB, sa hA, fun e => hba (Finset.singleton_inj.mp e)⟩
  · have hCB : ¬ C ⊆ B := fun hs => hag.not_four h.pair h.one (by simp) h₁ (by simp) h.nb
      (fun e => huC (Finset.mem_insert_of_mem e)) hu₁ (by simp [hcb, hca']) hca
      (hs ha) (hs hb) hu.1 (hs hc)
    obtain ⟨z, hz, hzB⟩ := Finset.not_subset.mp hCB
    obtain ⟨D, hd, hzd⟩ := hcov z hz
    obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp hcr.2
    have hvC : v ∈ C := by
      by_contra he
      apply hR
      refine ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_compl.mpr ?_⟩⟩
      simp [C] at he
      simp [he, hvs]
    have hdc : D ⊆ C := by
      by_contra hd'
      have hne : D ≠ B := fun e => hzB (e ▸ hzd)
      exact (hsep D hd hne).1.not_across h.triple ⟨⟨z, Finset.mem_inter.mpr ⟨hzd, hz⟩⟩, hd'⟩
        ⟨⟨v, Finset.mem_inter.mpr ⟨hv, hvC⟩⟩, fun e => huC (e hu.1)⟩
    exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hd, hdc⟩⟩

theorem Barrier.block_parts (h : Barrier T T' S a b c) (hx : x ∉ ({c, b, a} : Finset X))
    (hp : IsForestFamilyOff T T' x P) :
    ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ (∀ A ∈ Q, ¬ Across S A) ∧
      ∀ A ∈ Q, A = {c, b, a} ∨ ∃ B ∈ P, A ⊆ B := by
  by_cases he : ∀ A ∈ P, ¬ Across S A
  · exact ⟨P, hp, le_rfl, he, fun A ha => Or.inr ⟨A, ha, le_rfl⟩⟩
  push Not at he
  obtain ⟨B, hb, hcr⟩ := he
  let C : Finset X := {c, b, a}
  let R := (insert c (insert b (insert a S)))ᶜ
  have hRC : Disjoint R C := by
    refine Finset.disjoint_left.mpr fun z hz h => Finset.mem_compl.mp hz ?_
    simp [C] at h
    simp; tauto
  have hRS : Disjoint R S := Finset.disjoint_left.mpr fun _ hz h => Finset.mem_compl.mp hz
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hcov : ∀ z, z ∉ C → z ∈ S ∨ z ∈ R := by
    intro z hz
    simp [C] at hz
    simp [R, hz]; tauto
  have hR : ChainCond T' R := by
    intro hn hn'
    rw [show R = (insert c (insert b (insert a S)))ᶜ from rfl, compl_compl] at hn'
    exact compl_mem_edgeSplits (h.three hn' hn)
  have hcnt := h.budget (fun z hz => hp.cover z (fun e => hx (e ▸ hz)))
    (fun D hd hne => hp.sep D hd B hb hne) (hp.agree B hb) hcr
  obtain ⟨hq, hnc⟩ := cut_family hp h.side hR h.triple (pairsAgree_of_card_le_three
    Finset.card_le_three) h.disjoint hRC hRS hcov hx
  refine ⟨_, hq, cut_count hp h.side h.disjoint hRC hRS hb hcr hcnt, hnc, ?_⟩
  intro D hd
  rcases Finset.mem_insert.mp hd with h | h
  · exact .inl h
  right
  rcases Finset.mem_union.mp h with h | h <;>
    obtain ⟨A, ha, _, rfl⟩ := mem_trims.mp h <;> exact ⟨A, ha, Finset.inter_subset_left⟩

theorem Barrier.block (h : Barrier T T' S a b c) (hx : x ∉ ({c, b, a} : Finset X))
    (hp : IsForestFamilyOff T T' x P) :
    ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ ∀ A ∈ Q, ¬ Across S A := by
  obtain ⟨Q, hq, hc, hs, -⟩ := h.block_parts hx hp
  exact ⟨Q, hq, hc, hs⟩

variable {d : X} {L : Finset X}

/- If all parts respect the split just beyond the link `d,x` in the second tree,
put `x` back next to `d`, its cherry partner in the first tree. -/
theorem restore_guarded_link (hd : d ∉ L) (hx : x ∉ insert d L)
    (hc : {x, d} ∈ edgeSplits T) (hL : ChainCond T' L) (h₁ : ChainCond T' (insert d L))
    (hS : insert x (insert d L) ∈ edgeSplits T') (hp : IsForestFamilyOff T T' x P)
    (hn : ∀ A ∈ P, ¬ Across (insert x (insert d L)) A) : mafNumber T T' + 1 ≤ P.card := by
  let S := insert x (insert d L)
  have hxd : x ≠ d := fun h => hx (by simp [h])
  obtain ⟨A, ha, hdA⟩ := hp.cover d hxd.symm
  have hxA := hp.notMem A ha
  have hs : A ⊆ S := by
    by_contra h
    exact hn A ha ⟨⟨d, Finset.mem_inter.mpr ⟨hdA, by simp⟩⟩, h⟩
  let K : Finset X := ({x, d} : Finset X)ᶜ
  have hk : ChainCond T K := fun _ _ => compl_mem_edgeSplits hc
  have hk' : ChainCond T (insert d K) := by
    have he : insert d K = ({x} : Finset X)ᶜ := by
      ext z
      by_cases hz : z = d <;> simp [K, hz, hxd.symm]
    rw [he]
    exact fun _ _ => compl_mem_edgeSplits (singleton_mem_edgeSplits T x)
  have hk'' : ChainCond T (insert x (insert d K)) := by
    have he : insert x (insert d K) = Finset.univ := by ext; simp [K]; tauto
    simp [he, ChainCond]
  have hx' : x ∉ insert d K := by simp [K, hxd]
  have hd' : d ∉ K := by simp [K]
  have hag := pairsAgree_insert_link hk hk' hk'' hd' rfl hx' rfl hL h₁
    (fun _ _ => hS) hd rfl hx rfl hdA hxA (hp.agree A ha) (by
      intro z hz hz'
      have hzx : z ≠ x := fun he => hxA (he ▸ hz)
      have := hs hz
      simp only [S, Finset.mem_insert, hzx, hz', false_or] at this
      simp [K, hzx, hz', this])
  suffices ∃ Q, IsForestFamily T T' Q ∧ Q.card ≤ P.card by
    obtain ⟨Q, hQ, he⟩ := this
    exact hQ.mafNumber_succ_le.trans he
  refine hp.replace (Finset.mem_insert_self x A) hag ?_ ⟨A, ha, Finset.subset_insert _ _⟩ ?_
  · intro D hD hnd
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hnd
    have hzA := (Finset.mem_insert.mp hz').resolve_left fun he => hp.notMem D hD (he ▸ hz)
    rw [hp.eq_of_mem hD ha hz hzA]
    exact Finset.subset_insert _ _
  · intro D hD hdis
    have hne : A ≠ D := fun h => Finset.disjoint_left.mp hdis (h ▸ hdA)
      (Finset.mem_insert_of_mem hdA)
    have hsep := hp.sep A ha D hD hne
    have hxD := hp.notMem D hD
    have hdD : d ∉ D := fun h => Finset.disjoint_left.mp hdis h (Finset.mem_insert_of_mem hdA)
    refine ⟨separates_insert_cherry hc hdA hxD hdD (hp.ne D hD) hsep.1, ?_⟩
    by_cases h : A ⊆ {d}
    · have he : A = {d} := Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hdA)
      rw [he]
      by_cases h₀ : (D ∩ S).Nonempty
      · have h₁ : D ⊆ S := by_contra fun h' => hn D hD ⟨h₀, h'⟩
        have h₂ : D ⊆ L := by
          intro z hz
          have hz₁ : z ≠ x := fun e => hxD (e ▸ hz)
          have hz₂ : z ≠ d := fun e => hdD (e ▸ hz)
          simpa [S, hz₁, hz₂] using h₁ hz
        have h₃ : {x, d} ⊆ Lᶜ := by
          have hnL : x ∉ L := fun h' => hx (Finset.mem_insert_of_mem h')
          simp [Finset.insert_subset_iff, hd, hnL]
        exact (show Separates T' D {x, d} from ⟨L, hL ((hp.ne D hD).mono h₂)
          ⟨d, Finset.mem_compl.mpr hd⟩, h₂, h₃⟩).symm
      · exact ⟨S, hS, by simp [S, Finset.insert_subset_iff], fun z hz =>
          Finset.mem_compl.mpr fun h' => h₀ ⟨z, Finset.mem_inter.mpr ⟨hz, h'⟩⟩⟩
    · obtain ⟨z, hz, hzd⟩ := Finset.not_subset.mp h
      exact separates_insert_link hL h₁ (fun _ _ => hS) hd rfl hx rfl hdA hz
        (fun he => hzd (Finset.mem_singleton.mpr he)) hxD (hp.ne D hD) hsep.2

structure GuardedLink (T T' : UnrootedBinaryTree X) (L : Finset X) (d x a b c : X) : Prop where
  nd : d ∉ L
  nx : x ∉ insert d L
  cherry : {x, d} ∈ edgeSplits T
  before : ChainCond T' L
  middle : ChainCond T' (insert d L)
  barrier : Barrier T T' (insert x (insert d L)) a b c

theorem GuardedLink.maf_eq (h : GuardedLink T T' L d x a b c)
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  refine le_antisymm ?_ (mafNumber_le_of_deletesTo hd hd')
  obtain ⟨P, hp, hc⟩ := exists_family_off hd hd'
  have hx := Finset.disjoint_left.mp h.barrier.disjoint (Finset.mem_insert_self _ _)
  obtain ⟨Q, hq, hqp, hnc⟩ := h.barrier.block hx hp
  have he := restore_guarded_link h.nd h.nx h.cherry h.before h.middle h.barrier.side hq hnc
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
