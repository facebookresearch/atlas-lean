/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelForkRegroup
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Changing a cherry within a pendant triple

After a leaf of the old cherry is deleted, the choice of cherry within the triple does
not affect any restriction. This permits a single fork calculation for two configurations.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' V : UnrootedBinaryTree X}
  {x a b d : X} {A B C S L : Finset X} {P : Finset (Finset X)}

def RefinesOff (T V : UnrootedBinaryTree X) (x : X) : Prop :=
  ∀ A ∈ edgeSplits T, ∃ B ∈ edgeSplits V, ∀ z, z ≠ x → (z ∈ A ↔ z ∈ B)

theorem RefinesOff.sep (h : RefinesOff T V x) (ha : x ∉ A) (hb : x ∉ B)
    (hs : Separates T A B) : Separates V A B := by
  obtain ⟨D, hd, hi, ho⟩ := hs
  obtain ⟨E, he, hde⟩ := h D hd
  exact ⟨E, he, fun _ hz => (hde _ (fun e => ha (e ▸ hz))).mp (hi hz),
    fun _ hz => Finset.mem_compl.mpr fun hh => Finset.mem_compl.mp (ho hz)
      ((hde _ (fun e => hb (e ▸ hz))).mpr hh)⟩

theorem RefinesOff.agree (h : RefinesOff T V x) (h' : RefinesOff V T x) (ha : x ∉ A)
    (hag : PairsAgree T T' A) : PairsAgree V T' A := by
  intro B hb C hc h₁ h₂ hd
  have hxb : x ∉ B := fun hz => ha (hb hz)
  have hxc : x ∉ C := fun hz => ha (hc hz)
  exact Iff.trans ⟨h'.sep hxb hxc, h.sep hxb hxc⟩ (hag B hb C hc h₁ h₂ hd)

theorem RefinesOff.family (h : RefinesOff T V x) (h' : RefinesOff V T x)
    (hp : IsForestFamilyOff T T' x P) : IsForestFamilyOff V T' x P := by
  refine ⟨hp.disj, hp.cover, hp.notMem, hp.ne, fun A ha => h.agree h' (hp.notMem _ ha)
    (hp.agree A ha), fun A ha B hb hne => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp.sep A ha B hb hne
  exact ⟨h.sep (hp.notMem A ha) (hp.notMem B hb) h₁, h₂⟩

theorem RefinesOff.frame {f : X → Fork.Tag} (h : RefinesOff T V x) (h' : RefinesOff V T x)
    (hf : Fork.Frame T T' x f) : Fork.Frame V T' x f := by
  refine ⟨fun r => ?_, hf.right, hf.core, hf.unique, h.agree h' (by simp [Fork.coreSet]) hf.agree⟩
  obtain ⟨D, hd, he⟩ := hf.left r
  by_cases hm : D ∈ edgeSplits T
  · obtain ⟨E, hE, hde⟩ := h D hm
    exact ⟨E, fun _ _ => hE, fun z hz => (hde z hz).symm.trans (he z hz)⟩
  · exact ⟨D, fun h₁ h₂ => (hm (hd h₁ h₂)).elim, he⟩

theorem cherry_separated_split (hbx : b ≠ x) (hab : a ≠ b)
    (hc : {a, x} ∈ edgeSplits T) (ht : {b, a, x} ∈ edgeSplits T)
    (hS : S ∈ edgeSplits T) (ha : a ∈ S) (hb : b ∉ S) (hne : S ≠ {a, x}) :
    Compatible {a, b} S := by
  have hax' : a ∈ ({a, x} : Finset X) := by simp
  have hbx' : b ∉ ({a, x} : Finset X) := by simp [hab.symm, hbx]
  have ha' : a ∈ ({b, a, x} : Finset X) := by simp
  have hb' : b ∈ ({b, a, x} : Finset X) := by simp
  by_cases hx : x ∈ S
  · have hsub : ({a, x} : Finset X) ⊆ S := by simp [Finset.insert_subset_iff, ha, hx]
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp (show ¬ S ⊆ {a, x} from fun e =>
      hne (Finset.Subset.antisymm e hsub))
    have hut : u ∉ ({b, a, x} : Finset X) := fun e =>
      hb (((Finset.mem_insert.mp e).resolve_right hu') ▸ hu)
    refine .inr (.inr (.inr (Finset.disjoint_left.mpr ?_)))
    intro v hv hv'
    have hvt : v ∉ ({b, a, x} : Finset X) := by
      have hvx : v ≠ x := fun e => Finset.mem_compl.mp hv' (e.symm ▸ hx)
      have hn := Finset.mem_compl.mp hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn ⊢
      exact ⟨hn.2, hn.1, hvx⟩
    exact not_four hS ht ha ha' hu hut hb hb' (Finset.mem_compl.mp hv') hvt
  · refine .inr (.inr (.inl (Finset.disjoint_left.mpr ?_)))
    intro v hv hv'
    have hvx : v ≠ x := fun e => hx (e ▸ hv')
    have hva : v ≠ a := fun e => Finset.mem_compl.mp hv (by simp [e])
    exact not_four hS hc ha hax' hv' (by simp [hvx, hva]) hx (by simp) hb hbx'

theorem change_cherry (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b)
    (hc : {a, x} ∈ edgeSplits T) (ht : {b, a, x} ∈ edgeSplits T) :
    ∃ V : UnrootedBinaryTree X, {a, b} ∈ edgeSplits V ∧ RefinesOff T V x ∧ RefinesOff V T x := by
  classical
  let M : Finset X := {a, x}
  let N : Finset X := {a, b}
  let H := edgeSplits T \ {M, Mᶜ}
  let F := H ∪ {N, Nᶜ}
  have ha : a ∈ M := by simp [M]
  have hb : b ∉ M := by simp [M, hab.symm, hbx]
  have hx : x ∈ M := by simp [M]
  have hn : a ∈ N := by simp [N]
  have hn' : b ∈ N := by simp [N]
  have hnx : x ∉ N := by simp [N, hax.symm, hbx.symm]
  have hnm : M ≠ Mᶜ := fun h => Finset.mem_compl.mp (h ▸ ha : a ∈ Mᶜ) ha
  have hnn : N ≠ Nᶜ := fun h => Finset.mem_compl.mp (h ▸ hn : a ∈ Nᶜ) hn
  have hsub : H ⊆ edgeSplits T := Finset.sdiff_subset
  have hm : ∀ D ∈ H, Compatible N D := by
    intro D hd
    obtain ⟨hd, hne⟩ := Finset.mem_sdiff.mp hd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    by_cases had : a ∈ D
    · by_cases hbd : b ∈ D
      · exact .inr (.inl (Finset.disjoint_left.mpr fun z hz hz' =>
          Finset.mem_compl.mp hz'
            ((show N ⊆ D by simp [N, Finset.insert_subset_iff, had, hbd]) hz)))
      · exact cherry_separated_split hbx hab hc ht hd had hbd hne.1
    · by_cases hbd : b ∈ D
      · apply compatible_compl_right.mp
        exact cherry_separated_split hbx hab hc ht (compl_mem_edgeSplits hd)
          (Finset.mem_compl.mpr had) (by simp [hbd])
          (fun e => hne.2 (by rw [show M = Dᶜ from e.symm, compl_compl]))
      · exact .inl (by simp [N, Finset.disjoint_insert_left, had, hbd])
  have hX : 1 < Fintype.card X := by
    have := Finset.card_le_univ M
    rw [show M = {a, x} from rfl, Finset.card_pair hax] at this
    omega
  have hne : ∀ D ∈ F, D.Nonempty ∧ Dᶜ.Nonempty := by
    intro D hD
    rw [show F = H ∪ {N, Nᶜ} from rfl, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with hD | rfl | rfl
    · exact ⟨nonempty_of_mem_edgeSplits (hsub hD), compl_nonempty_of_mem_edgeSplits (hsub hD)⟩
    · exact ⟨⟨a, hn⟩, x, Finset.mem_compl.mpr hnx⟩
    · rw [compl_compl]; exact ⟨⟨x, Finset.mem_compl.mpr hnx⟩, a, hn⟩
  have hcN : Compatible N N := .inr (.inl (Finset.disjoint_left.mpr fun _ h h' =>
    Finset.mem_compl.mp h' h))
  have hN : ∀ D ∈ F, Compatible N D := by
    intro D hD
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with h | rfl | rfl
    · exact hm _ h
    · exact hcN
    · exact compatible_compl_right.mpr hcN
  obtain ⟨V, hv⟩ := (splits_equivalence hX F hne).mpr (by
    intro D hd E he
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | rfl | rfl
    · simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with he | rfl | rfl
      · exact compatible_of_mem_edgeSplits (hsub hd) (hsub he)
      · exact (hm _ hd).symm
      · exact (compatible_compl_left.mpr (hm _ hd)).symm
    · exact hN _ he
    · exact compatible_compl_left.mpr (hN _ he))
  obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits ht
  have hzn : z ∉ N := by
    have := Finset.mem_compl.mp hz
    simp only [N, Finset.mem_insert, Finset.mem_singleton, not_or] at this ⊢
    exact ⟨this.2.1, this.1⟩
  have hzm : z ∉ M := fun e => Finset.mem_compl.mp hz (Finset.mem_insert_of_mem e)
  have hnot : N ∉ edgeSplits T := fun h => not_four hc h ha hn hx hnx hb hn' hzm hzn
  have hdis : Disjoint H ({N, Nᶜ} : Finset (Finset X)) := by
    refine Finset.disjoint_left.mpr fun E he he' => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact hnot (hsub he)
    · exact hnot (by simpa using compl_mem_edgeSplits (hsub he))
  have hm' : ({M, Mᶜ} : Finset (Finset X)) ⊆ edgeSplits T := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hc, compl_mem_edgeSplits hc⟩
  have he : F = edgeSplits V := by
    apply Finset.eq_of_subset_of_card_le hv
    have hle := Finset.card_le_card hm'
    rw [Finset.card_pair hnm] at hle
    rw [show F = H ∪ {N, Nᶜ} from rfl, Finset.card_union_of_disjoint hdis,
      Finset.card_pair hnn, show H = edgeSplits T \ {M, Mᶜ} from rfl,
      Finset.card_sdiff_of_subset hm', Finset.card_pair hnm]
    have := edgeSplits_card T
    have := edgeSplits_card V
    omega
  refine ⟨V, hv (Finset.mem_union_right _ (Finset.mem_insert_self _ _)), ?_, ?_⟩
  · intro D hd
    by_cases hD : D ∈ ({M, Mᶜ} : Finset (Finset X))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · exact ⟨{a}, singleton_mem_edgeSplits V a, fun z hz => by simp [M, hz]⟩
      · exact ⟨_, compl_mem_edgeSplits (singleton_mem_edgeSplits V a), fun z hz => by simp [M, hz]⟩
    · exact ⟨D, hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd, hD⟩)), fun _ _ => Iff.rfl⟩
  · intro D hd
    rw [← he] at hd
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | rfl | rfl
    · exact ⟨D, hsub hd, fun _ _ => Iff.rfl⟩
    · exact ⟨_, ht, fun z hz => by simp [N, hz, or_comm]⟩
    · exact ⟨_, compl_mem_edgeSplits ht, fun z hz => by simp [N, hz, and_comm]⟩

theorem Fork.Frame.maf_eq_triple {Y : Type} [Fintype Y] [DecidableEq Y] {e : Y ↪ X}
    {U U' : UnrootedBinaryTree Y} {f : X → Fork.Tag} (h : Fork.Frame T T' x f)
    (hc : {a, x} ∈ edgeSplits T) (ht : {b, a, x} ∈ edgeSplits T)
    (hch : IsChain T' L [d, x, a, b]) (ha : f a = 0) (hb : f b = 0)
    (hs : ∀ z, z ≠ x → (z ∈ insert x (insert d L) ↔ Fork.col 0 (f z) = false))
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, _, hxL, haL, hbL, _, k₁, k₂, k₃, k₄⟩ := chain_facts hch
  let S := insert x (insert d L)
  let M := (insert a S)ᶜ
  have hx : x ∉ insert d L := by simp [hxL, hdx.symm]
  have ha' : a ∉ S := by simp [S, haL, hda.symm, hxa.symm]
  have hb' : b ∉ insert a S := by simp [S, hbL, hdb.symm, hxb.symm, hab.symm]
  obtain ⟨V, hv, htv, hvt⟩ := change_cherry hxa.symm hxb.symm hab hc ht
  have hgate : PairGate V T' S a b := ⟨ha', hb', hv, k₂.mem (Finset.mem_insert_self _ _) ha',
    k₃.mem (Finset.mem_insert_self _ _) hb', k₄⟩
  obtain ⟨P, hp, hp'⟩ := exists_family_off hd hd'
  obtain ⟨Q, hq, hqp, hn⟩ := (htv.frame hvt h).block (htv.family hvt hp) hgate
    (Finset.mem_insert_self _ _) hs ha hb
  have hM₁ : insert a M = Sᶜ := (flip_step ha').symm
  have hM₂ : insert x (insert a M) = (insert d L)ᶜ := by rw [hM₁, flip_step hx]
  have hM : ChainCond T' M := k₃.flip
  have hM' : ChainCond T' (insert a M) := hM₁.symm ▸ k₂.flip
  have hM'' : insert x (insert a M) ∈ edgeSplits T' := by
    rw [hM₂]
    exact compl_mem_edgeSplits (k₁.mem (Finset.mem_insert_self _ _) hx)
  have hqa := hvt.family htv hq
  have reverse : ∀ A ∈ Q, ¬ Across (insert x (insert a M)) A := by
    intro A hA hcr
    obtain ⟨v, hv⟩ := hcr.1
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp hcr.2
    rw [Finset.mem_inter, hM₁, Finset.mem_insert] at hv
    rw [hM₁, Finset.mem_insert, Finset.mem_compl, not_or, not_not] at hu'
    have hvs := Finset.mem_compl.mp (hv.2.resolve_left (fun he => hq.notMem A hA (he ▸ hv.1)))
    exact hn A hA ⟨⟨u, Finset.mem_inter.mpr ⟨hu, hu'.2⟩⟩, fun h => hvs (h hv.1)⟩
  have hxm : x ∉ insert a M := by rw [hM₁]; simp [S]
  have hxc : {x, a} ∈ edgeSplits T := by rwa [Finset.pair_comm]
  have := restore_guarded_link (by simp [M]) hxm hxc hM hM' hM'' hqa reverse
  exact le_antisymm (by omega) (mafNumber_le_of_deletesTo hd hd')

end WantedExt.Biology.TBRKernelWanted.Kernel
