/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCorridorCount
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A pair of corridors clears a break

A reversal adjacent to a broken four-leaf chain allows us to shorten the chain. The leaf
to restore forms a cherry at the near end for a double pair and at the far end for a triple.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x a b d : X} {S L : Finset X} {P : Finset (Finset X)}

def Reversal (T T' : UnrootedBinaryTree X) (x d a b : X) (S : Finset X) : Prop :=
  ∃ w v L R M, Corridor T x d w v L R ∧ Corridor T' x w d v M Sᶜ ∧ a ∈ R ∧ b ∈ R

def Broken (T : UnrootedBinaryTree X) (x d a b : X) : Prop :=
  ({x, d} ∈ edgeSplits T ∧ {a, b} ∈ edgeSplits T) ∨
    ({a, x} ∈ edgeSplits T ∧ {b, a, x} ∈ edgeSplits T)

theorem Reversal.clear (h : Reversal T T' x d a b (insert x (insert d L)))
    (hc : Broken T x d a b) (hch : IsChain T' L [d, x, a, b]) (hp : IsForestFamilyOff T T' x P) :
    Uncross T T' x P (insert x (insert d L)) := by
  obtain ⟨w, v, L₀, R, M, h₁, h₂, hr, hr'⟩ := h
  obtain ⟨_, hda, hdb, hxa, hxb, hab, _, _, haL, hbL, _, _, k₂, k₃, k₄⟩ := chain_facts hch
  let S := insert x (insert d L)
  have ha : a ∉ S := by simp [S, haL, hda.symm, hxa.symm]
  have hb : b ∉ insert a S := by simp [S, hbL, hdb.symm, hxb.symm, hab.symm]
  have hex : ∃ V : UnrootedBinaryTree X, {a, b} ∈ edgeSplits V ∧
      RefinesOff T V x ∧ RefinesOff V T x := by
    rcases hc with ⟨_, h⟩ | ⟨h, ht⟩
    · have hrefl : RefinesOff T T x := fun A hA => ⟨A, hA, fun _ _ => Iff.rfl⟩
      exact ⟨T, h, hrefl, hrefl⟩
    · exact change_cherry hxa.symm hxb.symm hab h ht
  obtain ⟨V, hv, htv, hvt⟩ := hex
  have hg : PairGate V T' S a b := ⟨ha, hb, hv, k₂.mem (Finset.mem_insert_self _ _) ha,
    k₃.mem (Finset.mem_insert_self _ _) hb, k₄⟩
  have he := h₁.block h₂ hp (V := V) (a := a) (b := b) (by simpa [S] using hg)
    (by simp) hr hr' htv hvt
  simpa using he

theorem Reversal.maf_eq (h : Reversal T T' x d a b (insert x (insert d L)))
    (hc : Broken T x d a b) (hch : IsChain T' L [d, x, a, b]) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨P, hp, hp'⟩ := exists_family_off hd hd'
  obtain ⟨Q, hq, hqp, hn⟩ := h.clear hc hch hp
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hL, hxL, haL, hbL, k₀, k₁, k₂, k₃, _⟩ := chain_facts hch
  let S := insert x (insert d L)
  have hx : x ∉ insert d L := by simp [hxL, hdx.symm]
  have ha' : a ∉ S := by simp [S, haL, hda.symm, hxa.symm]
  have hb' : b ∉ insert a S := by simp [S, hbL, hdb.symm, hxb.symm, hab.symm]
  refine le_antisymm ?_ (mafNumber_le_of_deletesTo hd hd')
  rcases hc with ⟨hnear, _⟩ | ⟨hfar, _⟩
  · have := restore_guarded_link hL hx hnear k₀ k₁
      (k₂.mem (Finset.mem_insert_self _ _) ha') hq hn
    omega
  let M := (insert a S)ᶜ
  have hM₁ : insert a M = Sᶜ := (flip_step ha').symm
  have hM₂ : insert x (insert a M) = (insert d L)ᶜ := by rw [hM₁, flip_step hx]
  have hM : ChainCond T' M := k₃.flip
  have hM' : ChainCond T' (insert a M) := hM₁.symm ▸ k₂.flip
  have hM'' : insert x (insert a M) ∈ edgeSplits T' := by
    rw [hM₂]
    exact compl_mem_edgeSplits (k₁.mem (Finset.mem_insert_self _ _) hx)
  have reverse : ∀ A ∈ Q, ¬ Across (insert x (insert a M)) A := by
    intro A hA hcr
    obtain ⟨z, hz⟩ := hcr.1
    obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp hcr.2
    rw [Finset.mem_inter, hM₁, Finset.mem_insert] at hz
    rw [hM₁, Finset.mem_insert, Finset.mem_compl, not_or, not_not] at hu'
    have hvs := Finset.mem_compl.mp (hz.2.resolve_left (fun he => hq.notMem A hA (he ▸ hz.1)))
    exact hn A hA ⟨⟨u, Finset.mem_inter.mpr ⟨hu, hu'.2⟩⟩, fun h => hvs (h hz.1)⟩
  have hxm : x ∉ insert a M := by rw [hM₁]; simp [S]
  have hxc : {x, a} ∈ edgeSplits T := by rwa [Finset.pair_comm]
  have := restore_guarded_link (by simp [M]) hxm hxc hM hM' hM'' hq reverse
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
