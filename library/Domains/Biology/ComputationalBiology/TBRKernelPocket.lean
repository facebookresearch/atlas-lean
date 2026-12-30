/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPartnerArms

/-!
# A singleton break beside a small branch

Suppose `d` is the cherry neighbour of `x` in one tree and of `y` in the other.
When an agreement part runs from `x` out of a four-leaf side containing all three,
`d` is alone and the part of `y` has room for at most one more leaf. We can then merge
`d` into that part after deleting `x`.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x d a b y z : X} {P : Finset (Finset X)} {A B K : Finset X}
  {F : Finpartition (Finset.univ : Finset X)}

theorem erased_avoids (hf : IsAgreementForest T T' F) (hA : A ∈ F.parts) (hx : x ∈ A)
    (ht : A ⊆ {b,a,x}) (hz : z ∈ A) (he : z = a ∨ z = b) (hk : K ∈ edgeSplits T')
    (hxk : x ∈ K) (ha : a ∉ K) (hb : b ∉ K) (hp : B ∈ F.parts.image (fun C => C.erase x)) :
    ¬ Across K B := by
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hp
  intro hc
  by_cases hne : D = A
  · subst D
    obtain ⟨w,hw⟩ := hc.1
    rw [Finset.mem_inter, Finset.mem_erase] at hw
    have hm := ht hw.1.2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact hb hw.2
    · exact ha hw.2
    · exact hw.1.1 rfl
  · have hcr : Across K A := ⟨⟨x,Finset.mem_inter.mpr ⟨hx,hxk⟩⟩, fun hs =>
      he.elim (fun h => ha (h ▸ hs hz)) (fun h => hb (h ▸ hs hz))⟩
    exact ((isAgreementForest_iff.mp hf).2 D hD A hA hne).2.not_across hk
      (hc.mono (Finset.erase_subset _ _)) hcr

structure Pocket (T T' : UnrootedBinaryTree X) (x d a b y z : X) : Prop where
  front : RouteEnd T T' x d a b
  ne : d ≠ y
  other : y ≠ x
  cherry : {d,y} ∈ edgeSplits T
  side : {x,d,y,z} ∈ edgeSplits T'
  first : a ∉ ({x,d,y,z} : Finset X)
  second : b ∉ ({x,d,y,z} : Finset X)

theorem Pocket.maf_eq (h : Pocket T T' x d a b y z) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' + 1 := by
  apply h.front.reduce hd hd'
  intro F hf A hA hx ht w hw he P hp heq hs
  let K : Finset X := {x,d,y,z}
  have hk : K ∈ edgeSplits T' := h.side
  have hn : ∀ D ∈ P, ¬ Across K D := fun D hD => erased_avoids hf hA hx ht hw he hk
    (by simp [K]) h.first h.second (heq ▸ hD)
  obtain ⟨B,hB,hy⟩ := hp.cover y h.other
  have hdk : d ∈ K := by simp [K]
  have hyk : y ∈ K := by simp [K]
  have hsub : B ⊆ K := (avoid_or_inside (hn B hB)).resolve_left
    (fun hh => Finset.disjoint_left.mp hh hy hyk)
  have hnb : d ∉ B := fun hm => h.ne (Finset.mem_singleton.mp
    (hp.eq_of_mem hB hs hm (Finset.mem_singleton_self _) ▸ hy)).symm
  have hsize : B ⊆ {y,z} := by
    intro v hv
    have h₁ := (Finset.mem_insert.mp (hsub hv)).resolve_left (fun e => hp.notMem _ hB (e ▸ hv))
    exact (Finset.mem_insert.mp h₁).resolve_left (fun e => hnb (e ▸ hv))
  refine hp.merge hd hd' hs hB hnb (pairsAgree_of_card_le_three
    ((Finset.card_le_card (Finset.insert_subset_insert d hsize)).trans Finset.card_le_three)) ?_
  intro D hD hne hne'
  have hnd : d ∉ D := fun hm => hne' (hp.eq_of_mem hD hs hm (Finset.mem_singleton_self _))
  have hny : y ∉ D := fun hm => hne (hp.eq_of_mem hD hB hm hy)
  refine ⟨separates_insert_cherry h.cherry hy hnd hny (hp.ne D hD)
    (hp.sep _ hB _ hD hne.symm).1, ?_⟩
  rcases avoid_or_inside (hn D hD) with hdis | hi
  · exact ⟨K,hk,Finset.insert_subset hdk hsub,fun _ hm =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hm)⟩
  · have hz : D ⊆ {z} := by
      intro v hv
      have h₁ := (Finset.mem_insert.mp (hi hv)).resolve_left (fun e => hp.notMem _ hD (e ▸ hv))
      have h₂ := (Finset.mem_insert.mp h₁).resolve_left (fun e => hnd (e ▸ hv))
      exact (Finset.mem_insert.mp h₂).resolve_left (fun e => hny (e ▸ hv))
    obtain ⟨v,hv⟩ := hp.ne _ hD
    have hzD : z ∈ D := Finset.mem_singleton.mp (hz hv) ▸ hv
    have hne₀ : z ≠ d := fun e => hnd (e ▸ hzD)
    have hne₁ : z ∉ B := fun hm => hne (hp.eq_of_mem hD hB hzD hm)
    exact ((separates_singleton T' (x := z) (B := insert d B) (by simp [hne₀,hne₁])).mono
      hz le_rfl).symm

end WantedExt.Biology.TBRKernelWanted.Kernel
