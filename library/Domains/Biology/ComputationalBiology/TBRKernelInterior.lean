/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelFree
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Excluding a protected attachment on an interior edge

A protected branch next to a pair would give a shadow in one of the trees.
The pair need not be in the tree containing the attachment.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E F S G H : Finset X} {x d a b c : X} {n : ℕ}

theorem Run.near_edges (h : Run T T' G H (n + 2)) :
    ∃ c ∈ G ∩ H, insert c Gᶜ ∈ edgeSplits T ∧ insert c Hᶜ ∈ edgeSplits T' := by
  cases h with | @step U V _ c h hc hc' _ _ =>
  cases h with | @step A B _ u _ _ _ hu hu' =>
  refine ⟨c,by simp,?_,?_⟩
  · rw [← flip_step hc]
    exact compl_mem_edgeSplits (hu.mem (Finset.mem_insert_self _ _) hc)
  · rw [← flip_step hc']
    exact compl_mem_edgeSplits (hu'.mem (Finset.mem_insert_self _ _) hc')

theorem Bridge.near_edges (h : Bridge T T' S D F G) (hr : Run T T' G Fᶜ (n + 2)) :
    ∃ c, c ∉ F ∧ c ∉ S ∧ c ∉ D ∧ insert c (D ∪ S) ∈ edgeSplits T ∧
      insert c F ∈ edgeSplits T' := by
  obtain ⟨c,hc,he,he'⟩ := hr.near_edges
  rw [Finset.mem_inter,Finset.mem_compl] at hc
  rw [compl_compl] at he'
  have hu : D ∪ S = Gᶜ := by ext z; rw [Finset.mem_union,h.arms.mem,or_comm]
  exact ⟨c,hc.2,Finset.disjoint_right.mp h.arms.dv hc.1,Finset.disjoint_right.mp h.arms.uv hc.1,
    by rwa [hu],he'⟩

theorem Bridge.protected_left (h : Bridge T T' S D F G) (hn : NoShadows T T')
    (hs : Heavy T T' Sᶜ) (hp : PairArm T T' D F) (hr : Run T T' G Fᶜ (n + 2)) : False := by
  obtain ⟨d,x,a,b,hp,rfl⟩ := hp
  obtain ⟨c,hc,hcs,hcd,hc₁,hc₂⟩ := h.near_edges hr
  have hf := hp.free h.first.right hn.toBasicReduced hs hc hcs h.arms.du
  refine PairArm.rule hp hn (R := S) (S := ∅) (fun _ _ => h.side) (by simp [ChainCond])
    (.inl ⟨hf,rfl⟩) hc ?_ (by simp) ?_ (by simpa using hc₂)
  · rw [Finset.pair_comm d x,Finset.disjoint_insert_right]
    exact ⟨hcs,h.arms.du⟩
  · rwa [Finset.pair_comm d x,Finset.insert_union]

theorem Bridge.protected_right (h : Bridge T T' S D F G) (hn : NoShadows T T')
    (hs : Heavy T T' Sᶜ) (hp : PairArm T' T F D) (hr : Run T T' G Fᶜ (n + 2)) : False := by
  obtain ⟨d,x,a,b,hp,rfl⟩ := hp
  obtain ⟨c,hc,hcs,hcd,hc₁,hc₂⟩ := h.near_edges hr
  obtain ⟨_,_,_,_,_,_,hd,hx,ha,_⟩ := chain_facts hp.chain
  simp only [Finset.mem_compl,not_not] at hd hx ha
  have hf : FreeSide T T' a S := by
    obtain ⟨p,q,r,hg⟩ := hs
    exact ⟨p,q,r,hg,fun he => Finset.disjoint_left.mp h.arms.du (Heavy.inside hg he) ha⟩
  refine PairArm.rule hp hn.flip (R := ∅) (S := S) (by simp [ChainCond]) (fun _ _ => h.side)
    (.inr ⟨hf,rfl⟩) hcd (by simp) ?_ ?_ (by rwa [Finset.insert_union])
  · simp [hcs, Finset.disjoint_right.mp h.arms.du hd, Finset.disjoint_right.mp h.arms.du hx]
  · rw [Finset.union_empty,Finset.pair_comm d x]
    exact hc₂

def InteriorSingle (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ x a b D F G, EndPair T' T x a b → Bridge T T' {x} D F G →
    (PairArm T T' D F ∨ PairArm T' T F D) → ∀ n, Run T T' G Fᶜ (n+2) → False

theorem interior_of_single (hn : NoShadows T T') (hs : InteriorSingle T T') : InteriorOK T T' := by
  intro S D F G h hc hp n hr
  rcases hc with hh | ⟨x,rfl,a,b,hx⟩
  · exact hp.elim (fun ha => h.protected_left hn hh ha hr) (fun ha => h.protected_right hn hh ha hr)
  · exact hs x a b D F G hx h hp n hr

end WantedExt.Biology.TBRKernelWanted.Kernel
