/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelObstructions
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A protected branch next to a pair

A protecting triple can contain a cherry of the other tree only if it is pendant
in that tree as well. Thus a break facing a second pair cannot lose a leaf to the
protecting triple: that would give a guard in the reverse direction.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S D E M K L : Finset X} {x d a b c p q r : X}

theorem Barrier.triple_size (h : Barrier T T' S p q r) : ({r,q,p} : Finset X).card = 3 := by
  have hq := h.nb
  have hr := h.nc
  simp only [Finset.mem_insert,not_or] at hq hr
  simp [hq.1,hr.1,hr.2.1]

theorem Barrier.has_cherry (h : Barrier T' T Sᶜ p q r) (hp : {a,b} ∈ edgeSplits T)
    (hne : a ≠ b) (ha : a ∈ ({r,q,p} : Finset X)) (hb : b ∈ ({r,q,p} : Finset X)) :
    {r,q,p} ∈ edgeSplits T := by
  have hi := Heavy.inside h
  have hs : S ∈ edgeSplits T := by simpa using compl_mem_edgeSplits h.side
  have h₀ := Finset.card_le_card hi
  rw [h.triple_size] at h₀
  have haS := hi ha
  have hbS := hi hb
  have hpair : ({a,b} : Finset X) ⊆ S := by simp [Finset.insert_subset_iff,haS,hbS]
  obtain ⟨w,hw⟩ := compl_nonempty_of_mem_edgeSplits hs
  have hw' : w ∉ S := Finset.mem_compl.mp hw
  have hw₀ : w ∉ ({a,b} : Finset X) := fun e => hw' (hpair e)
  have hcard := Finset.card_pair hne
  have h₁ : S.erase p ∈ edgeSplits T := by
    have he : S.erase p = (insert p Sᶜ)ᶜ := by ext z; simp
    rw [he]; exact compl_mem_edgeSplits h.one
  have h₂ : (S.erase p).erase q ∈ edgeSplits T := by
    have he : (S.erase p).erase q = (insert q (insert p Sᶜ))ᶜ := by ext z; simp
    rw [he]; exact compl_mem_edgeSplits h.two
  have hpS : p ∈ S := hi (by simp)
  have hqS : q ∈ S.erase p := Finset.mem_erase.mpr
    ⟨fun e => h.nb (by simp [e]),hi (by simp)⟩
  have hp' := tip_avoids_large hs hpS (fun _ _ => h₁) hp (by omega) (by omega) hw' hw₀
  by_cases hle : S.card ≤ 3
  · rwa [Finset.eq_of_subset_of_card_le hi (h.triple_size ▸ hle)]
  have hq' := tip_avoids_large h₁ hqS (fun _ _ => h₂) hp (by omega)
    (by rw [Finset.card_erase_of_mem hpS]; omega)
    (fun e => hw' (Finset.mem_of_mem_erase e)) hw₀
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp' hq' ha hb
  have he₁ := (ha.resolve_right (not_or.mpr ⟨Ne.symm hq'.1,Ne.symm hp'.1⟩))
  have he₂ := (hb.resolve_right (not_or.mpr ⟨Ne.symm hq'.2,Ne.symm hp'.2⟩))
  exact (hne (he₁.trans he₂.symm)).elim

theorem PairGate.no_terminal_triple (g : PairGate T T' (insert a (insert b L)) x d)
    (hn : BasicReduced T T') (hb : b ∉ L) (ha : a ∉ insert b L)
    (hp : {a,b} ∈ edgeSplits T) (hk : insert a (insert b L) ∈ edgeSplits T)
    (hc : (insert a (insert b L)).card = 3) (hl : ChainCond T' (insert b L)) : False := by
  rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb] at hc
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
  let H : Finset X := {a,b,w}
  have he : insert a Hᶜ = ({b,w} : Finset X)ᶜ := (flip_step ha).symm
  have he' : insert b (insert a Hᶜ) = ({w} : Finset X)ᶜ := by rw [he,← flip_step hb]
  have hg : Heavy T' T Hᶜ := by
    refine ⟨a,b,w,by simp [H],by rw [he]; simp,by rw [he']; simp,
      by rw [Finset.pair_comm]; exact hp,?_,compl_mem_edgeSplits g.edge,?_,?_,?_⟩
    · have eq : ({w,b,a} : Finset X) = {a,b,w} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rwa [eq]
    · rw [he]
      exact hl.flip.mem (Finset.mem_compl.mpr ha) (by simp : b ∉ ({b,w} : Finset X)ᶜ)
    · rw [he']; exact compl_mem_edgeSplits (singleton_mem_edgeSplits T' w)
    · rw [he']
      have hh : insert w ({w} : Finset X)ᶜ = Finset.univ := by ext z; simp
      simp [hh,ChainCond]
  exact hg.no_pair hn.guard (by rw [compl_compl]; exact ⟨x,d,g⟩)

theorem Front.free (h : Front T T' d x a b {x,d} M) (hm : M ∈ edgeSplits T')
    (hn : BasicReduced T T') (hr : Heavy T T' Sᶜ) (hcm : c ∉ M) (hcs : c ∉ S)
    (hdis : Disjoint S {x,d}) : FreeSide T T' a S := by
  obtain ⟨p,q,r,hg⟩ := hr
  refine ⟨p,q,r,hg,?_⟩
  intro ha
  obtain ⟨L,hb,haL,hp,_,hl,g,he⟩ := PairArm.reverse h
  have hi := Heavy.inside hg
  have hk := hg.triple
  have hck : c ∉ ({r,q,p} : Finset X) := fun e => hcs (hi e)
  have hkx : x ∉ ({r,q,p} : Finset X) := fun e => Finset.disjoint_left.mp hdis (hi e) (by simp)
  have hkd : d ∉ ({r,q,p} : Finset X) := fun e => Finset.disjoint_left.mp hdis (hi e) (by simp)
  have hxa : x ∈ M := by rw [← he]; simp
  have haa : a ∈ M := by rw [← he]; simp
  have hsub := split_include (T := T') (fun _ _ => hm) (fun _ _ => hk) haa ha hxa hkx hcm hck
  have hs : ({r,q,p} : Finset X) ⊆ insert a (insert b L) := by
    intro z hz
    have hzM := hsub hz
    rw [← he] at hzM
    exact (Finset.mem_insert.mp ((Finset.mem_insert.mp hzM).resolve_left
      (fun e => hkd (e ▸ hz)))).resolve_left (fun e => hkx (e ▸ hz))
  have hc' : c ∉ insert a (insert b L) := by
    intro e; apply hcm; rw [← he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e)
  have heq := end_of_split hl (fun _ _ => hk) hs haL ha hc' (by rw [hg.triple_size]; decide)
  have ht := hg.has_cherry hp (fun e => haL (by simp [e])) ha (by rw [← heq]; simp)
  exact g.no_terminal_triple hn hb haL hp (by rwa [heq]) (by rw [heq,hg.triple_size]) hl

end WantedExt.Biology.TBRKernelWanted.Kernel
