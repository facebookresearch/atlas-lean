/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelDoubleTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Cutting a forest at a split

When one part crosses a split, all other parts avoid the cut. Regrouping a bounded family
of parts suffices to move the cut without changing any of the rest of the forest.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D E S R : Finset X} {x a b : X} {P : Finset (Finset X)}

def Uncross (T T' : UnrootedBinaryTree X) (x : X) (P : Finset (Finset X)) (S : Finset X) : Prop :=
  ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ ∀ A ∈ Q, ¬ Across S A

theorem separates_disjoint (h : Separates T A B) : Disjoint A B := by
  obtain ⟨_, _, h₁, h₂⟩ := h
  exact Finset.disjoint_left.mpr fun _ ha hb => Finset.mem_compl.mp (h₂ hb) (h₁ ha)

theorem uncross_replace (hp : IsForestFamilyOff T T' x P) {U V : Finset (Finset X)}
    (hU : U ⊆ P) (hcard : V.card ≤ U.card)
    (hcover : ∀ D ∈ U, ∀ z ∈ D, ∃ B ∈ V, z ∈ B)
    (hx : ∀ B ∈ V, x ∉ B) (hne : ∀ B ∈ V, B.Nonempty)
    (hag : ∀ B ∈ V, PairsAgree T T' B)
    (hvv : ∀ B ∈ V, ∀ D ∈ V, B ≠ D → Separates T B D ∧ Separates T' B D)
    (hvp : ∀ B ∈ V, ∀ D ∈ P, D ∉ U → Separates T B D ∧ Separates T' B D)
    (hs : ∀ D ∈ P, D ∉ U → ¬ Across S D) (hs' : ∀ B ∈ V, ¬ Across S B) : Uncross T T' x P S := by
  classical
  let Q := V ∪ (P \ U)
  have mem : ∀ {D}, D ∈ Q ↔ D ∈ V ∨ D ∈ P ∧ D ∉ U := by simp [Q]
  have sep : ∀ B ∈ Q, ∀ D ∈ Q, B ≠ D → Separates T B D ∧ Separates T' B D := by
    intro B hb D hd hbd
    rcases mem.mp hb with hb | ⟨hb, hb'⟩ <;> rcases mem.mp hd with hd | ⟨hd, hd'⟩
    · exact hvv B hb D hd hbd
    · exact hvp B hb D hd hd'
    · have h := hvp D hd B hb hb'
      exact ⟨h.1.symm, h.2.symm⟩
    · exact hp.sep B hb D hd hbd
  refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_, sep⟩, ?_, ?_⟩
  · intro B hb D hd hbd
    exact separates_disjoint (sep B hb D hd hbd).1
  · intro z hz
    obtain ⟨B, hb, hm⟩ := hp.cover z hz
    by_cases hu : B ∈ U
    · obtain ⟨D, hd, hzD⟩ := hcover B hu z hm
      exact ⟨D, mem.mpr (.inl hd), hzD⟩
    · exact ⟨B, mem.mpr (.inr ⟨hb, hu⟩), hm⟩
  · exact fun B hb => (mem.mp hb).elim (hx B) fun h => hp.notMem B h.1
  · exact fun B hb => (mem.mp hb).elim (hne B) fun h => hp.ne B h.1
  · exact fun B hb => (mem.mp hb).elim (hag B) fun h => hp.agree B h.1
  · have h := Finset.card_union_le V (P \ U)
    rw [Finset.card_sdiff_of_subset hU] at h
    have := Finset.card_le_card hU
    exact h.trans (by omega)
  · exact fun B hb => (mem.mp hb).elim (hs' B) fun h => hs B h.1 h.2

theorem split_and_add (hp : IsForestFamilyOff T T' x P) (hs : S ∈ edgeSplits T')
    (hb : B ∈ P) (hcr : Across S B) (hz : {a} ∈ P) (ha : a ∉ B) (has : a ∉ S)
    (hag : PairsAgree T T' (insert a (B \ S)))
    (hleft : Separates T (insert a (B \ S)) (B ∩ S))
    (hother : ∀ D ∈ P, D ≠ B → D ≠ {a} →
      Separates T (insert a (B \ S)) D ∧ Separates T' (insert a (B \ S)) D) :
    Uncross T T' x P S := by
  have hne : B ≠ {a} := fun h => ha (h.symm ▸ Finset.mem_singleton_self a)
  let U := insert a (B \ S)
  let V := B ∩ S
  have hu : U ⊆ Sᶜ := Finset.insert_subset (Finset.mem_compl.mpr has)
    (fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2)
  have hv : V ⊆ S := Finset.inter_subset_right
  have hvb : V ⊆ B := Finset.inter_subset_left
  have hright : Separates T' U V := (show Separates T' V U from ⟨S, hs, hv, hu⟩).symm
  refine uncross_replace hp (U := {B, {a}}) (V := {U, V})
    (by simp [Finset.insert_subset_iff, hb, hz])
    (by rw [Finset.card_pair hne]; exact Finset.card_le_two) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro D hd z hm
    rcases Finset.mem_insert.mp hd with rfl | h
    · by_cases hzs : z ∈ S
      · exact ⟨V, by simp, Finset.mem_inter.mpr ⟨hm, hzs⟩⟩
      · exact ⟨U, by simp, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hm, hzs⟩)⟩
    · rw [Finset.mem_singleton.mp h, Finset.mem_singleton] at hm
      exact ⟨U, by simp, hm.symm ▸ Finset.mem_insert_self _ _⟩
  · intro D hd hm
    rcases Finset.mem_insert.mp hd with h | h
    · rw [h, show U = insert a (B \ S) from rfl, Finset.mem_insert] at hm
      exact hm.elim (fun e => hp.notMem _ hz (Finset.mem_singleton.mpr e))
        (fun he => hp.notMem _ hb (Finset.mem_sdiff.mp he).1)
    · exact hp.notMem _ hb (hvb (Finset.mem_singleton.mp h ▸ hm))
  · intro D hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Finset.insert_nonempty _ _
    · exact hcr.1
  · intro D hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hag
    · exact (hp.agree B hb).mono hvb
  · intro D hd E he hde
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd he
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact absurd rfl hde
    · exact ⟨hleft, hright⟩
    · exact ⟨hleft.symm, hright.symm⟩
    · exact absurd rfl hde
  · intro D hd E he hnu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hnu
    rcases hd with rfl | rfl
    · exact hother E he hnu.1 hnu.2
    · have h := hp.sep B hb E he (Ne.symm hnu.1)
      exact ⟨h.1.mono hvb le_rfl, h.2.mono hvb le_rfl⟩
  · intro D hd hnu
    have hdb : D ≠ B := fun e => hnu (by simp [e])
    exact fun h => (hp.sep D hd B hb hdb).2.not_across hs h hcr
  · intro D hd hcross
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · obtain ⟨z, hz⟩ := hcross.1
      rw [Finset.mem_inter] at hz
      exact Finset.mem_compl.mp (hu hz.1) hz.2
    · exact hcross.2 hv

structure PairGate (T T' : UnrootedBinaryTree X) (S : Finset X) (a b : X) : Prop where
  ha : a ∉ S
  hb : b ∉ insert a S
  pair : {a, b} ∈ edgeSplits T
  edge : S ∈ edgeSplits T'
  one : insert a S ∈ edgeSplits T'
  two : ChainCond T' (insert b (insert a S))

theorem PairGate.cross_add (g : PairGate T T' S a b) (hp : IsForestFamilyOff T T' x P)
    (hB : B ∈ P) (hcr : Across S B) (hy : ∃ y ∈ B, y ∉ insert b (insert a S))
    (h : (a ∈ B ∧ {b} ∈ P ∧ b ∉ B) ∨ (b ∈ B ∧ {a} ∈ P ∧ a ∉ B)) : Uncross T T' x P S := by
  obtain ⟨y, hy, hy'⟩ := hy
  have h₁ : ChainCond T' S := fun _ _ => g.edge
  have h₂ : ChainCond T' (insert a S) := fun _ _ => g.one
  have h₃ := g.two
  have hba : b ≠ a := fun he => g.hb (by simp [he])
  have hbs : b ∉ S := fun he => g.hb (Finset.mem_insert_of_mem he)
  have hybs : y ∉ insert a S := fun he => hy' (Finset.mem_insert_of_mem he)
  have hyS : y ∉ S := fun he => hybs (Finset.mem_insert_of_mem he)
  have hyB : y ∈ B \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
  have hne : (B \ S).Nonempty := ⟨y, hyB⟩
  have hsep := separates_of_agree (hp.agree B hB) Finset.sdiff_subset Finset.inter_subset_left
    (show Disjoint (B \ S) (B ∩ S) from Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)
    hne hcr.1 (show Separates T' (B \ S) (B ∩ S) from
      (show Separates T' (B ∩ S) (B \ S) from ⟨S, g.edge, Finset.inter_subset_right,
        fun _ hz => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2⟩).symm)
  have ag := (hp.agree B hB).mono (Finset.sdiff_subset (t := S))
  have aux : ∀ {u v : X}, u ∉ S → v ∉ S → u ∈ B → v ∉ B → {v} ∈ P →
      {v, u} ∈ edgeSplits T → PairsAgree T T' (insert v (B \ S)) →
      (∀ D ∈ P, D ≠ B → v ∉ D → Separates T' (insert v (B \ S)) D) → Uncross T T' x P S := by
    intro u v hu hv huB hvB hvP hc hag hh
    have hu' := Finset.mem_sdiff.mpr ⟨huB, hu⟩
    refine split_and_add hp g.edge hB hcr hvP hvB hv hag (separates_insert_cherry hc hu'
      (fun h => hv (Finset.mem_inter.mp h).2) (fun h => hu (Finset.mem_inter.mp h).2) hcr.1 hsep) ?_
    intro D hd hdb hdv
    have huv : v ∉ D := fun h => hdv (hp.eq_of_mem hd hvP h (Finset.mem_singleton_self _))
    have hud : u ∉ D := fun h => hdb (hp.eq_of_mem hd hB h huB)
    have hsep' : Separates T (B \ S) D := (hp.sep B hB D hd hdb.symm).1.mono
      Finset.sdiff_subset le_rfl
    exact ⟨separates_insert_cherry hc hu' huv hud (hp.ne D hd) hsep', hh D hd hdb huv⟩
  rcases h with ⟨ha, hb, hb'⟩ | ⟨hb, ha, ha'⟩
  · apply aux g.ha hbs ha hb' hb (by rw [Finset.pair_comm]; exact g.pair)
    · exact pairsAgree_insert_link (P₀ := ∅) (P₁ := {a}) (P₂ := {b, a})
        (by simp [ChainCond]) (fun _ _ => singleton_mem_edgeSplits _ _)
        (fun _ _ => by rw [Finset.pair_comm]; exact g.pair) (by simp) rfl (by simp [hba]) rfl
        h₁ h₂ h₃ g.ha rfl g.hb rfl (Finset.mem_sdiff.mpr ⟨ha, g.ha⟩)
        (fun h => hb' (Finset.mem_sdiff.mp h).1) ag
        (fun _ hz _ => iff_of_false (Finset.notMem_empty _) (Finset.mem_sdiff.mp hz).2)
    · intro D hd hne hn
      have hya : y ≠ a := fun he => hybs (by simp [he])
      exact separates_insert_link h₁ h₂ h₃ g.ha rfl g.hb rfl (Finset.mem_sdiff.mpr ⟨ha, g.ha⟩)
        hyB hya hn (hp.ne D hd) ((hp.sep B hB D hd hne.symm).2.mono Finset.sdiff_subset le_rfl)
  · let M := (insert b (insert a S))ᶜ
    have em : insert b M = (insert a S)ᶜ := (flip_step g.hb).symm
    have em' : insert a (insert b M) = Sᶜ := by rw [em, ← flip_step g.ha]
    have m₁ : ChainCond T' M := h₃.flip
    have m₂ : ChainCond T' (insert b M) := em.symm ▸ h₂.flip
    have m₃ : ChainCond T' (insert a (insert b M)) := em'.symm ▸ h₁.flip
    have hbm : b ∉ M := by simp [M]
    have ham : a ∉ insert b M := by rw [em]; simp
    apply aux hbs g.ha hb ha' ha g.pair
    · let K := ({a, b} : Finset X)ᶜ
      have e₁ : insert b K = ({a} : Finset X)ᶜ := by
        ext z; by_cases he : z = b <;> simp [he, K, hba]
      have e₂ : insert a (insert b K) = Finset.univ := by rw [e₁]; ext; simp
      have ht₀ : ChainCond T K := fun _ _ => compl_mem_edgeSplits g.pair
      have ht₁ : ChainCond T (insert b K) := by
        rw [e₁]; exact fun _ _ => compl_mem_edgeSplits (singleton_mem_edgeSplits _ _)
      have ht₂ : ChainCond T (insert a (insert b K)) := by simp [e₂, ChainCond]
      refine pairsAgree_insert_link ht₀ ht₁ ht₂ (by simp [K]) rfl (by rw [e₁]; simp) rfl
        m₁ m₂ m₃ hbm rfl ham rfl (Finset.mem_sdiff.mpr ⟨hb, hbs⟩)
        (fun h => ha' (Finset.mem_sdiff.mp h).1) ag ?_
      intro z hz hzb
      obtain ⟨hz, hzS⟩ := Finset.mem_sdiff.mp hz
      have hza : z ≠ a := fun h => ha' (h ▸ hz)
      simp [K, M, hza, hzb, hzS]
    · intro D hd hne hn
      have hyb : y ≠ b := fun he => hy' (by simp [he])
      exact separates_insert_link m₁ m₂ m₃ hbm rfl ham rfl (Finset.mem_sdiff.mpr ⟨hb, hbs⟩)
        hyB hyb hn (hp.ne D hd) ((hp.sep B hB D hd hne.symm).2.mono Finset.sdiff_subset le_rfl)

theorem PairGate.obstruction (g : PairGate T T' S a b) (hp : IsForestFamilyOff T T' x P)
    (hx : x ∈ S) (hn : ¬ Uncross T T' x P S) :
    ∃ B ∈ P, Across S B ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ insert b (insert a S) := by
  classical
  have hcross : ∃ B ∈ P, Across S B := by
    by_contra! h
    exact hn ⟨P, hp, le_rfl, h⟩
  obtain ⟨B, hb, hcr⟩ := hcross
  obtain ⟨u, hu⟩ := hcr.1
  rw [Finset.mem_inter] at hu
  let C : Finset X := {a, b}
  let R := (insert b (insert a S))ᶜ
  have hba : b ≠ a := fun he => g.hb (by simp [he])
  have hbs : b ∉ S := fun h => g.hb (Finset.mem_insert_of_mem h)
  have hsc : Disjoint S C := by simp [C, g.ha, hbs]
  have hrc : Disjoint R C := by simp [C, R]
  have hrs : Disjoint R S := Finset.disjoint_left.mpr fun _ hz h =>
    Finset.mem_compl.mp hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hcov : ∀ z, z ∉ C → z ∈ S ∨ z ∈ R := by
    intro z hz
    simp [C] at hz
    simp [R, hz]; tauto
  have hxc := Finset.disjoint_left.mp hsc hx
  have huc := Finset.disjoint_left.mp hsc hu.2
  have insuff : ¬ (if (B ∩ R).Nonempty then 2 else 1) ≤ (P.filter (· ⊆ C)).card := by
    intro h
    obtain ⟨hq, hs⟩ := cut_family hp g.edge g.two.flip g.pair
      (pairsAgree_of_card_le_three (Finset.card_le_two.trans (by decide))) hsc hrc hrs hcov hxc
    exact hn ⟨_, hq, cut_count hp g.edge hsc hrc hrs hb hcr h, hs⟩
  have hcases : (a ∈ B ∧ b ∈ B) ∨ (B ∩ R).Nonempty := by
    by_cases h : (B ∩ R).Nonempty
    · exact .inr h
    simp only [h, ↓reduceIte] at insuff
    obtain ⟨v, hv, hvS⟩ := Finset.not_subset.mp hcr.2
    have hvc : v ∈ C := by
      by_contra hn
      exact h ⟨v, Finset.mem_inter.mpr ⟨hv, (hcov v hn).resolve_left hvS⟩⟩
    have hcb : C ⊆ B := by
      intro z hz
      by_contra hzB
      obtain ⟨D, hd, hzd⟩ := hp.cover z (fun e => hxc (e ▸ hz))
      have hne : D ≠ B := fun e => hzB (e ▸ hzd)
      have hdc : D ⊆ C := by
        by_contra hdc
        exact (hp.sep D hd B hb hne).1.not_across g.pair
          ⟨⟨z, Finset.mem_inter.mpr ⟨hzd, hz⟩⟩, hdc⟩
          ⟨⟨v, Finset.mem_inter.mpr ⟨hv, hvc⟩⟩, fun he => huc (he hu.1)⟩
      exact insuff (Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hd, hdc⟩⟩)
    exact .inl ⟨hcb (by simp [C]), hcb (by simp [C])⟩
  have hbad : ¬ (B ∩ R).Nonempty := by
    rintro ⟨v, hv⟩
    have hrv : (B ∩ R).Nonempty := ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hvB := hv.1
    have hv' := Finset.mem_compl.mp hv.2
    have hv₁ : v ∉ insert a S := fun he => hv' (Finset.mem_insert_of_mem he)
    have hu₁ : u ∈ insert a S := Finset.mem_insert_of_mem hu.2
    have one : ∀ {w : X} {L : Finset X}, w ∈ C → L ∈ edgeSplits T' → ChainCond T' (insert w L) →
        w ∉ L → u ∈ L → v ∉ insert w L → w ∉ B → {w} ∈ P := by
      intro w L hw hl hi hwL huL hvL hwB
      obtain ⟨D, hd, hm⟩ := hp.cover w (fun e => hxc (e ▸ hw))
      have hne : D ≠ B := fun e => hwB (e ▸ hm)
      have hs := between_part (hp.sep D hd B hb hne).2 (P₀ := L) (fun _ _ => hl) hi
        (Finset.subset_insert _ _) (fun _ hy hy' => (Finset.mem_insert.mp hy).resolve_right hy')
        hwL (Finset.mem_insert_self _ _) hm hu.1 huL hvB hvL
      rwa [← Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hm)]
    have sa := one (w := a) (by simp [C]) g.edge (fun _ _ => g.one) g.ha hu.2 hv₁
    have sb := one (w := b) (by simp [C]) g.one g.two g.hb hu₁ hv'
    have hnot := fun h => hn (g.cross_add hp hb hcr ⟨v, hvB, hv'⟩ h)
    by_cases ha : a ∈ B
    · by_cases hb' : b ∈ B
      · exact (hp.agree B hb).not_four g.pair g.one (by simp) (Finset.mem_insert_self _ _)
          (by simp) g.hb huc hu₁ (Finset.disjoint_left.mp hrc hv.2) hv₁ ha hb' hu.1 hvB
      · exact hnot (.inl ⟨ha, sb hb', hb'⟩)
    by_cases hb' : b ∈ B
    · exact hnot (.inr ⟨hb', sa ha, ha⟩)
    simp only [hrv, ↓reduceIte] at insuff
    exact insuff (Finset.one_lt_card_iff.mpr ⟨{b}, {a}, Finset.mem_filter.mpr ⟨sb hb', by simp [C]⟩,
      Finset.mem_filter.mpr ⟨sa ha, by simp [C]⟩, fun he => hba (Finset.singleton_inj.mp he)⟩)
  obtain ⟨ha, hb'⟩ := hcases.resolve_right hbad
  exact ⟨B, hb, hcr, ha, hb', fun z hz => by
    by_contra h
    exact hbad ⟨z, Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr h⟩⟩⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
