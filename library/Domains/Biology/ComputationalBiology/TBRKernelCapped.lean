/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelBridge
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Adjacent ends facing pendant triples

A triple makes its opposite end a single leaf protected on the side of the break.
Two such leaves cannot meet at one junction: their protecting cuts can be made
simultaneously, even if the two triples occur in different trees.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N S R A B : Finset X} {x d y a b c : X}

def Capped (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop :=
  ∃ d S, D = {d} ∧ E = insert d S ∧ d ∉ S ∧ Heavy T' T Sᶜ

def SingleArm (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop :=
  ∃ d x a b, D = {d} ∧ E = {d,x} ∧ SingleFront T T' x d a b

def PairArm (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop :=
  ∃ d x a b, Front T T' d x a b D E ∧ D = {x, d}

theorem Front.capped (h : Front T T' d x a b {d} E) : Capped T T' {d} E := by
  obtain ⟨hdx, hda, hdb, hxa, hxb, hab, hd, hx, ha, hb, _, h₁, h₂, h₃, h₄⟩ := chain_facts h.chain
  rcases h.ends with ⟨he, _⟩ | ⟨_, hp, ht⟩
  · have he' : x ∈ ({d} : Finset X) := by rw [he]; simp
    exact (hdx (Finset.mem_singleton.mp he').symm).elim
  let L := insert d Eᶜ
  have hx' : x ∉ L := by simp [L, hdx.symm, hx]
  have ha' : a ∉ insert x L := by simp [L, hda.symm, hxa.symm, ha]
  have hb' : b ∉ insert a (insert x L) := by simp [L, hdb.symm, hxb.symm, hab.symm, hb]
  refine ⟨d, Lᶜ, rfl, ?_, by simp [L], ?_⟩
  · unfold L
    rw [← flip_step hd, compl_compl]
  · rw [compl_compl]
    exact ⟨x,a,b,hx',ha',hb',hp,ht,h₁.mem (Finset.mem_insert_self _ _) hx',
      h₂.mem (Finset.mem_insert_self _ _) ha', h₃.mem (Finset.mem_insert_self _ _) hb', h₄⟩

theorem Light.cases (h : Light T T' D E) : Capped T T' D E ∨ SingleArm T T' D E := by
  rcases h with ⟨d,x,a,b,h,rfl⟩ | hh
  · exact .inl h.capped
  · exact .inr hh

theorem Burden.cases (h : Burden T T' D E) :
    Capped T T' D E ∨ SingleArm T T' D E ∨ PairArm T T' D E := by
  rcases h with ⟨d,x,a,b,h⟩ | hh
  · rcases h.ends with ⟨he,-⟩ | ⟨he,-⟩
    · exact .inr (.inr ⟨d,x,a,b,h,he⟩)
    · subst D; exact .inl h.capped
  · exact .inr (.inl hh)

theorem Arms.edge (h : Arms D U V) (hv : V ∈ edgeSplits T) : D ∪ U ∈ edgeSplits T := by
  have he : D ∪ U = Vᶜ := by ext z; rw [Finset.mem_union, h.mem]
  rw [he]; exact compl_mem_edgeSplits hv

theorem Heavy.inside (h : Barrier T' T Sᶜ a b c) : ({c,b,a} : Finset X) ⊆ S := by
  intro z hz
  exact by_contra fun he => Finset.disjoint_right.mp h.disjoint hz (Finset.mem_compl.mpr he)

theorem Heavy.split (h : Heavy T T' Sᶜ) : S ∈ edgeSplits T ∧ 3 ≤ S.card := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨by simpa using compl_mem_edgeSplits h.side, by simpa using h.many⟩

theorem Heavy.shield (hh : Heavy T T' Sᶜ) (hx : x ∉ S) (hdis : Disjoint S R) :
    Shield T T' x S R := by
  obtain ⟨a,b,c,h⟩ := hh
  refine .inr ⟨a,b,c,h,Finset.mem_compl.mpr hx,?_⟩
  rintro ⟨⟨z,hz⟩,-⟩
  rw [Finset.mem_inter] at hz
  exact Finset.disjoint_left.mp hdis (Heavy.inside h hz.1) hz.2

theorem triple_avoids (hS : S ∈ edgeSplits T) (hc : 3 ≤ S.card) (hx : x ∉ S)
    (hK : A ∈ edgeSplits T) (ha : A.card ≤ 3) (hx' : x ∉ A) : ¬ Across S A := by
  rintro ⟨⟨z,hz⟩, hn⟩
  rw [Finset.mem_inter] at hz
  obtain ⟨p, hp, hps⟩ := Finset.not_subset.mp hn
  have hsub := split_include (T := T) (fun _ _ => hK) (fun _ _ => hS) hz.1 hz.2 hp hps hx' hx
  exact hn (Finset.eq_of_subset_of_card_le hsub (ha.trans hc)).ge

theorem Junction.capped_same (h : Junction T T' D E U M V N) (hn : Reduced T T')
    (h₁ : Capped T T' D E) (h₂ : Capped T T' U M) : False := by
  obtain ⟨d,S,rfl,rfl,hd,hs⟩ := h₁
  obtain ⟨e,R,rfl,rfl,he,hr⟩ := h₂
  have hde : d ≠ e := by simpa using h.left.du
  have hdis := h.right.du
  have hdr : d ∉ R := fun hh => Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hh)
  have hes : e ∉ S := fun hh => Finset.disjoint_right.mp hdis (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hh)
  have hsr := hdis.mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  have hch : {d,e} ∈ edgeSplits T := by simpa using h.left.edge h.second.left
  have hcov : Covering T' d e S R := by
    refine ⟨fun _ _ => hs.split.1, fun _ _ => hr.split.1, hd, hdr, hes, he, ?_⟩
    simpa only [Finset.insert_union, Finset.union_insert, Finset.insert_comm d e] using
      h.right.edge h.second.right
  exact hn.near' d e ⟨hde, S, R, .inl ⟨hcov, hch, hs.shield hd hsr, hr.shield hdr hsr.symm⟩⟩

theorem Junction.capped_opposite (h : Junction T T' D E U M V N) (hn : Reduced T T')
    (h₁ : Capped T T' D E) (h₂ : Capped T' T M U) : False := by
  obtain ⟨d,S,rfl,rfl,hd,hs⟩ := h₁
  obtain ⟨e,R,rfl,rfl,he,hr⟩ := h₂
  have hdu := Finset.disjoint_singleton_left.mp h.left.du
  have hes := Finset.disjoint_singleton_right.mp h.right.du
  simp only [Finset.mem_insert, not_or] at hdu hes
  have hcov : Covering T d e R ∅ := by
    refine ⟨fun _ _ => hr.split.1, by simp [ChainCond], hdu.2, by simp, he, by simp, ?_⟩
    simpa only [Finset.singleton_union, Finset.union_empty] using h.left.edge h.second.left
  have hcov' : Covering T' d e S ∅ := by
    refine ⟨fun _ _ => hs.split.1, by simp [ChainCond], hd, by simp, hes.2, by simp, ?_⟩
    simpa only [Finset.union_empty, Finset.insert_union, Finset.union_singleton,
      Finset.insert_comm d e] using h.right.edge h.second.right
  have hshield : Shield T' T d S R := by
    obtain ⟨a,b,c,hg⟩ := hs
    exact .inr ⟨a,b,c,hg,Finset.mem_compl.mpr hd,
      triple_avoids hr.split.1 hr.split.2 hdu.2 hg.triple Finset.card_le_three
        (Finset.disjoint_left.mp hg.disjoint (Finset.mem_compl.mpr hd))⟩
  exact hn.near d e ⟨hdu.1, R, S, .inr ⟨hcov,hcov',hr.shield hdu.2 (by simp),hshield⟩⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
