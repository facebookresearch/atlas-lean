/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelForkSum

/-!
# Regrouping the leaves at a fork

Split every old part by the six exterior cells and collect the four central leaves
in a new part. When there is an anchor the number of parts does not increase.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Fork

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x : X} {f : X → Tag} {A B C S : Finset X} {P : Finset (Finset X)} {i j : Tag}
  {r : Region}

theorem Displays.sep (h : Displays T x f r) (ha : A.Nonempty) (hb : B.Nonempty)
    (hxa : x ∉ A) (hxb : x ∉ B) (hd : ∀ u ∈ A, ∀ v ∈ B, r (f u) ≠ r (f v)) :
    Separates T A B := by
  obtain ⟨D, hs, hr⟩ := h
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hflip : ∀ u ∈ A, ∀ v ∈ B, (u ∈ D ↔ v ∉ D) := by
    intro u hu v hv
    rw [hr u (fun e => hxa (e ▸ hu)), hr v (fun e => hxb (e ▸ hv))]
    exact (show ∀ a b : Bool, a ≠ b → (a = true ↔ ¬b = true) by decide) _ _ (hd u hu v hv)
  by_cases h₁ : a ∈ D
  · have hb' := (hflip a ha b hb).mp h₁
    exact ⟨D, hs.mem h₁ hb', fun u hu => (hflip u hu b hb).mpr hb',
      fun v hv => Finset.mem_compl.mpr ((hflip a ha v hv).mp h₁)⟩
  · have hb' : b ∈ D := by_contra fun he => h₁ ((hflip a ha b hb).mpr he)
    exact (show Separates T B A from ⟨D, hs.mem hb' h₁, fun v hv => by_contra fun he =>
      h₁ ((hflip a ha v hv).mpr he), fun u hu => Finset.mem_compl.mpr fun h =>
      (hflip u hu b hb).mp h hb'⟩).symm

theorem ext_core : ∀ i : Tag, inside i = false →
    (∃ k, ∀ j, inside j = true → row k i ≠ row k j) ∧
    (∃ k, ∀ j, inside j = true → col k i ≠ col k j) := by
  intro i; fin_cases i <;> decide

theorem ext_cells : ∀ i j : Tag, inside i = false → inside j = false → i ≠ j →
    (∃ k, row k i ≠ row k j) ∨ (∃ k, col k i ≠ col k j) := by
  intro i; fin_cases i <;> decide

def extTags : Finset Tag := {0, 1, 2, 3, 4, 5}

theorem ext_iff : ∀ i : Tag, i ∈ extTags ↔ inside i = false := by decide

def piece (f : X → Tag) (A : Finset X) (i : Tag) := A.filter fun z => f z = i

def slices (f : X → Tag) (A : Finset X) :=
  (extTags.filter fun i => sees f A i = true).image (piece f A)

omit [Fintype X] in
theorem mem_slices : B ∈ slices f A ↔
    ∃ i, inside i = false ∧ B.Nonempty ∧ B = piece f A i := by
  rw [slices, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    obtain ⟨z, hz, h⟩ := sees_iff.mp he
    exact ⟨i, (ext_iff i).mp hi, ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩, rfl⟩
  · rintro ⟨i, hi, hn, rfl⟩
    obtain ⟨z, hz⟩ := hn
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    exact ⟨i, Finset.mem_filter.mpr ⟨(ext_iff i).mpr hi, sees_iff.mpr ⟨z, hz, he⟩⟩, rfl⟩

theorem Frame.sep_core (h : Frame T T' x f) (hxa : x ∉ A) (hb : B ∈ slices f A) :
    Separates T B (coreSet x f) ∧ Separates T' B (coreSet x f) := by
  obtain ⟨i, hi, hn, rfl⟩ := mem_slices.mp hb
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := ext_core i hi
  obtain ⟨z, hz, he⟩ := h.core 6 rfl
  have hm : (coreSet x f).Nonempty :=
    ⟨z, mem_coreSet.mpr ⟨hz, he.symm ▸ (show inside 6 = true from rfl)⟩⟩
  have hxb : x ∉ piece f A i := fun h => hxa (Finset.mem_filter.mp h).1
  have hxc : x ∉ coreSet x f := by simp [coreSet]
  refine ⟨(h.left k).sep hn hm hxb hxc ?_, (h.right l).sep hn hm hxb hxc ?_⟩
  · intro u hu v hv
    rw [(Finset.mem_filter.mp hu).2]
    exact hk _ (mem_coreSet.mp hv).2
  · intro u hu v hv
    rw [(Finset.mem_filter.mp hu).2]
    exact hl _ (mem_coreSet.mp hv).2

theorem Frame.sep_slices (h : Frame T T' x f) (hxa : x ∉ A) (hag : PairsAgree T T' A)
    (hb : B ∈ slices f A) (hc : C ∈ slices f A) (hne : B ≠ C) :
    Separates T B C ∧ Separates T' B C := by
  obtain ⟨i, hi, hn, rfl⟩ := mem_slices.mp hb
  obtain ⟨j, hj, hm, rfl⟩ := mem_slices.mp hc
  have hij : i ≠ j := fun he => hne (he ▸ rfl)
  have sub : ∀ k, piece f A k ⊆ A := fun _ => Finset.filter_subset _ _
  have hx : ∀ k, x ∉ piece f A k := fun k he => hxa (sub k he)
  have hdis : Disjoint (piece f A i) (piece f A j) := Finset.disjoint_left.mpr
    fun _ h₁ h₂ => hij ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have aux : ∀ r : Region, r i ≠ r j → ∀ u ∈ piece f A i, ∀ v ∈ piece f A j,
      r (f u) ≠ r (f v) := by
    intro r hr u hu v hv
    rwa [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
  rcases ext_cells i j hi hj hij with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hs := (h.left k).sep hn hm (hx i) (hx j) (aux _ hk)
    exact ⟨hs, separates_of_agree hag.symm (sub i) (sub j) hdis hn hm hs⟩
  · have hs := (h.right k).sep hn hm (hx i) (hx j) (aux _ hk)
    exact ⟨separates_of_agree hag (sub i) (sub j) hdis hn hm hs, hs⟩

theorem Frame.regroup (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P) (hb : B ∈ P)
    (ha : anchor (sees f B) = true) (hs : ∀ z, z ≠ x → (z ∈ S ↔ col 0 (f z) = false)) :
    Uncross T T' x P S := by
  classical
  let Q := insert (coreSet x f) (P.biUnion (slices f))
  have hm : ∀ A ∈ Q, A = coreSet x f ∨ ∃ D ∈ P, A ∈ slices f D := by
    intro A hA
    simpa only [Q, Finset.mem_insert, Finset.mem_biUnion] using hA
  have sub : ∀ {A D}, A ∈ slices f D → A ⊆ D := by
    intro A D hh
    obtain ⟨_, _, _, rfl⟩ := mem_slices.mp hh
    exact Finset.filter_subset _ _
  have hcard : Q.card ≤ P.card := by
    have ht := h.sum_bound hp hb ha
    have hle : (P.biUnion (slices f)).card ≤ ∑ A ∈ P, count (sees f A) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun A _ => ?_)
      rw [count_eq]
      exact Finset.card_image_le
    exact (Finset.card_insert_le _ _).trans (by omega)
  refine uncross_replace hp (U := P) (V := Q) le_rfl hcard ?_ ?_ ?_ ?_ ?_
    (fun _ _ _ he hn => (hn he).elim) (fun _ he hn => (hn he).elim) ?_
  · intro D hd z hz
    have hzx : z ≠ x := fun e => hp.notMem D hd (e ▸ hz)
    by_cases hi : inside (f z) = true
    · exact ⟨_, Finset.mem_insert_self _ _, mem_coreSet.mpr ⟨hzx, hi⟩⟩
    · have hz' : z ∈ piece f D (f z) := Finset.mem_filter.mpr ⟨hz, rfl⟩
      have hq : piece f D (f z) ∈ slices f D :=
        mem_slices.mpr ⟨f z, Bool.eq_false_iff.mpr hi, ⟨z, hz'⟩, rfl⟩
      exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨D, hd, hq⟩), hz'⟩
  · intro D hd
    rcases hm D hd with rfl | ⟨E, he, hd'⟩
    · simp [coreSet]
    · exact fun e => hp.notMem E he (sub hd' e)
  · intro D hd
    rcases hm D hd with rfl | ⟨E, _, hd'⟩
    · obtain ⟨z, hz, he⟩ := h.core 6 rfl
      exact ⟨z, mem_coreSet.mpr ⟨hz, by rw [he]; rfl⟩⟩
    · obtain ⟨_, _, hn, -⟩ := mem_slices.mp hd'
      exact hn
  · intro D hd
    rcases hm D hd with rfl | ⟨E, he, hd'⟩
    · exact h.agree
    · exact (hp.agree E he).mono (sub hd')
  · intro D hd E he hne
    rcases hm D hd with rfl | ⟨U, hu, hd'⟩ <;> rcases hm E he with rfl | ⟨V, hv, he'⟩
    · exact (hne rfl).elim
    · have hh := h.sep_core (hp.notMem V hv) he'
      exact ⟨hh.1.symm, hh.2.symm⟩
    · exact h.sep_core (hp.notMem U hu) hd'
    · by_cases huv : U = V
      · subst V
        exact h.sep_slices (hp.notMem U hu) (hp.agree U hu) hd' he' hne
      · obtain ⟨h₁, h₂⟩ := hp.sep U hu V hv huv
        exact ⟨h₁.mono (sub hd') (sub he'), h₂.mono (sub hd') (sub he')⟩
  · rintro D hd ⟨⟨z, hz⟩, hn⟩
    rw [Finset.mem_inter] at hz
    apply hn
    intro y hy
    rcases hm D hd with rfl | ⟨E, he, hd'⟩
    · obtain ⟨hne, hi⟩ := mem_coreSet.mp hy
      rw [hs y hne]
      exact (show ∀ i, inside i = true → col 0 i = false by decide) _ hi
    · have hxe := hp.notMem E he
      rw [hs y (fun e => hxe (e ▸ sub hd' hy))]
      have h₁ := (hs z (fun e => hxe (e ▸ sub hd' hz.1))).mp hz.2
      obtain ⟨i, -, -, rfl⟩ := mem_slices.mp hd'
      rw [(Finset.mem_filter.mp hy).2, ← (Finset.mem_filter.mp hz.1).2]
      exact h₁

theorem Frame.block (h : Frame T T' x f) (hp : IsForestFamilyOff T T' x P)
    {a b : X} (g : PairGate T T' S a b) (hx : x ∈ S)
    (hs : ∀ z, z ≠ x → (z ∈ S ↔ col 0 (f z) = false)) (ha : f a = 0) (hb : f b = 0) :
    Uncross T T' x P S := by
  by_contra hn
  obtain ⟨B, hB, hcr, haB, _, hsub⟩ := g.obstruction hp hx hn
  have hm : sees f B 0 = true := sees_iff.mpr ⟨a, haB, ha⟩
  have h₃ : sees f B 3 = false := by
    apply Bool.eq_false_iff.mpr
    intro hsee
    obtain ⟨z, hz, h₁⟩ := sees_iff.mp hsee
    have hzx : z ≠ x := fun e => hp.notMem B hB (e ▸ hz)
    have hz' := hsub hz
    simp only [Finset.mem_insert] at hz'
    rcases hz' with rfl | rfl | he
    · rw [hb] at h₁; contradiction
    · rw [ha] at h₁; contradiction
    · have := (hs z hzx).mp he
      rw [h₁] at this; contradiction
  obtain ⟨z, hz⟩ := hcr.1
  rw [Finset.mem_inter] at hz
  have hzs := (hs z (fun e => hp.notMem B hB (e ▸ hz.1))).mp hz.2
  have hv := sees_of_mem (f := f) hz.1
  have hi : ∀ i : Tag, col 0 i = false → i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 := by decide
  have hanc : anchor (sees f B) = true := by
    simp only [anchor, hm, h₃, Bool.not_false, Bool.true_and, Bool.or_eq_true]
    rcases hi _ hzs with e | e | e | e | e | e | e | e <;> rw [e] at hv <;> tauto
  exact hn (h.regroup hp hB hanc hs)

/- A leaf deletion at a 2|2 break. `d,x` and `a,b` are cherries of `T`, and the
second tree orders them consecutively along a chain. -/
theorem Frame.maf_eq {Y : Type} [Fintype Y] [DecidableEq Y] {e : Y ↪ X}
    {U U' : UnrootedBinaryTree Y} (h : Frame T T' x f)
    {a b d : X} {L : Finset X} (hc : {x, d} ∈ edgeSplits T) (hc' : {a, b} ∈ edgeSplits T)
    (hch : IsChain T' L [d, x, a, b]) (ha : f a = 0) (hb : f b = 0)
    (hs : ∀ z, z ≠ x → (z ∈ insert x (insert d L) ↔ col 0 (f z) = false))
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hL, hxL, haL, hbL, k₀, k₁, k₂, k₃, k₄⟩ := chain_facts hch
  have hx : x ∉ insert d L := by simp [hxL, hdx.symm]
  have ha' : a ∉ insert x (insert d L) := by simp [haL, hda.symm, hxa.symm]
  have hb' : b ∉ insert a (insert x (insert d L)) := by
    simp [hbL, hdb.symm, hxb.symm, hab.symm]
  have hgate : PairGate T T' (insert x (insert d L)) a b :=
    ⟨ha', hb', hc', k₂.mem (Finset.mem_insert_self _ _) ha',
      k₃.mem (Finset.mem_insert_self _ _) hb', k₄⟩
  obtain ⟨P, hp, hp'⟩ := exists_family_off hd hd'
  obtain ⟨Q, hq, hqp, hn⟩ := h.block hp hgate (Finset.mem_insert_self _ _) hs ha hb
  have := restore_guarded_link hL hx hc k₀ k₁ hgate.edge hq hn
  exact le_antisymm (by omega) (mafNumber_le_of_deletesTo hd hd')

end WantedExt.Biology.TBRKernelWanted.Kernel.Fork
