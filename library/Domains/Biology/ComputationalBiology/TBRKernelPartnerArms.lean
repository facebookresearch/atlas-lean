/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPartnerTest

/-!
# A protected end next to a singleton break
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N S A : Finset X} {x d a b y : X}

theorem pair_misses (hX : 5 < Fintype.card X) (hp : {d,x} ∈ edgeSplits T)
    (ha : A ∈ edgeSplits T) (hc : A.card = 3) (hd : d ∉ A) : x ∉ A := by
  intro hx
  have hh : ¬ A ⊆ {d,x} := fun h => by
    have := (Finset.card_le_card h).trans Finset.card_le_two
    omega
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hh
  have hn : ¬ Finset.univ ⊆ {d,x} ∪ A := by
    intro he
    have := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at this
    have : ({d,x} : Finset X).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w,-,hw⟩ := Finset.not_subset.mp hn
  rw [Finset.mem_union, not_or] at hw
  exact not_four hp ha (by simp) hx (by simp) hd hz' hz hw.1 hw.2

theorem Junction.single_cap (h : Junction T T' D E U M V N) (hn : NoPartners T T')
    (h₁ : SingleArm T T' D E) (h₂ : Capped T T' U M) : False := by
  obtain ⟨d,x,a,b,rfl,rfl,hf⟩ := h₁
  obtain ⟨y,S,rfl,rfl,hy,hs⟩ := h₂
  have hdy : d ≠ y := by simpa using h.left.du
  have hd := Finset.disjoint_left.mp h.right.du (by simp : d ∈ ({d,x} : Finset X))
  have hx := Finset.disjoint_left.mp h.right.du (by simp : x ∈ ({d,x} : Finset X))
  simp only [Finset.mem_insert, not_or] at hd hx
  have hdx : d ≠ x := fun e => hf.other (by simp [e])
  have hl : Covering T d y ∅ ∅ := by
    refine ⟨by simp [ChainCond],by simp [ChainCond],by simp,by simp,by simp,by simp,?_⟩
    simpa using h.left.edge h.second.left
  have hr : Covering T' d y S {x} := by
    refine ⟨fun _ _ => hs.split.1, fun _ _ => singleton_mem_edgeSplits _ _,hd.2,
      by simp [hdx],hy,by simp [Ne.symm hx.1],?_⟩
    have he : ({d,x} : Finset X) ∪ insert y S = insert d (insert y (S ∪ {x})) := by
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    rw [← he]; exact h.right.edge h.second.right
  obtain ⟨p,q,r,hg⟩ := hs
  exact hn.partner x d a b y ∅ S ⟨hf.routeEnd,hdy,hl,hr,.inr ⟨⟨p,q,r,hg,fun he => hx.2
    (Heavy.inside hg he)⟩,rfl⟩⟩

theorem Junction.single_cap_flip (h : Junction T T' D E U M V N) (hn : NoPartners T T')
    (hX : 5 < Fintype.card X) (h₁ : SingleArm T T' D E) (h₂ : Capped T' T M U) : False := by
  obtain ⟨d,x,a,b,rfl,rfl,hf⟩ := h₁
  obtain ⟨y,S,rfl,rfl,hy,hs⟩ := h₂
  have hd := Finset.disjoint_singleton_left.mp h.left.du
  have hy' := Finset.disjoint_singleton_right.mp h.right.du
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hy'
  have hdx : d ≠ x := fun e => hf.other (by simp [e])
  have hl : Covering T d y S ∅ := by
    refine ⟨fun _ _ => hs.split.1,by simp [ChainCond],hd.2,by simp,hy,by simp,?_⟩
    simpa only [Finset.union_empty,Finset.singleton_union] using h.left.edge h.second.left
  have hr : Covering T' d y ∅ {x} := by
    refine ⟨by simp [ChainCond],fun _ _ => singleton_mem_edgeSplits _ _,by simp,
      by simp [hdx],by simp,by simp [hy'.2],?_⟩
    rw [Finset.empty_union, Finset.insert_comm d y]
    have hedge := h.right.edge h.second.right
    rw [Finset.union_singleton] at hedge
    exact hedge
  obtain ⟨p,q,r,hg⟩ := hs
  have hc : ({r,q,p} : Finset X).card = 3 := by
    have := hg.many
    have hq := hg.nb
    have hr := hg.nc
    simp only [Finset.mem_insert, not_or] at hq hr
    simp [hq.1,hr.1,hr.2.1]
  have hx := pair_misses hX hf.cherry hg.triple hc (fun he => hd.2 (Heavy.inside hg he))
  exact hn.partner x d a b y S ∅ ⟨hf.routeEnd,hd.1,hl,hr,.inl ⟨⟨p,q,r,hg,hx⟩,rfl⟩⟩

def SingleRest (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ D E U M V N, Junction T T' D E U M V N → SingleArm T T' D E →
    (SingleArm T T' U M ∨ PairArm T T' U M ∨ SingleArm T' T M U ∨ PairArm T' T M U) →
    -9 ≤ value T T' D E + value T T' U M + value T T' V N

theorem singleOK_of_rest (hn : NoPartners T T') (hX : 5 < Fintype.card X)
    (hs : SingleRest T T') : SingleOK T T' := by
  intro D E U M V N h hf hb
  refine hs _ _ _ _ _ _ h hf ?_
  rcases hb with hb | hb
  · rcases hb.cases with hh | hh | hh
    · exact (h.single_cap hn hf hh).elim
    · exact .inl hh
    · exact .inr (.inl hh)
  · exact .inr (.inr (hb.cases.resolve_left (h.single_cap_flip hn hX hf)))

end WantedExt.Biology.TBRKernelWanted.Kernel
