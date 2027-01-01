/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelVirtual

/-!
# Simultaneous barriers and deletion next to a fork

When forming one barrier, the only new part not contained in an old one is the triple of
the barrier. Thus formation preserves earlier cuts which do not divide that triple.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x y a b c : X} {M N S L D : Finset X} {P : Finset (Finset X)}

omit [Fintype X] in
theorem Across.mono {B : Finset X} (h : Across S D) (hs : D ⊆ B) : Across S B :=
  ⟨h.1.mono (Finset.inter_subset_inter hs le_rfl), fun he => h.2 (hs.trans he)⟩

theorem Barrier.block_keep (h : Barrier T T' S a b c) (hx : x ∉ ({c, b, a} : Finset X))
    (hp : IsForestFamilyOff T T' x P) (hn : ¬ Across L {c, b, a}) (hl : ∀ A ∈ P, ¬ Across L A) :
    ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ ∀ A ∈ Q, ¬ Across S A ∧ ¬ Across L A := by
  obtain ⟨Q, hq, hc, hs, hm⟩ := h.block_parts hx hp
  refine ⟨Q, hq, hc, fun A ha => ⟨hs A ha, ?_⟩⟩
  intro hcr
  rcases hm A ha with rfl | ⟨B, hb, hh⟩
  · exact hn hcr
  · exact hl B hb (hcr.mono hh)

def Shield (T T' : UnrootedBinaryTree X) (x : X) (M N : Finset X) : Prop :=
  M = ∅ ∨ ∃ a b c, Barrier T' T Mᶜ a b c ∧ x ∈ Mᶜ ∧ ¬ Across N {c, b, a}

theorem Shield.cut (h : Shield T T' x M N) (hp : IsForestFamilyOff T T' x P)
    (hn : ∀ A ∈ P, ¬ Across N A) :
    ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ ∀ A ∈ Q, ¬ Across M A ∧ ¬ Across N A := by
  rcases h with rfl | ⟨a, b, c, h, hx, ht⟩
  · exact ⟨P, hp, le_rfl, fun A ha => ⟨by simp [Across], hn A ha⟩⟩
  have hx' := Finset.disjoint_left.mp h.disjoint hx
  obtain ⟨Q, hq, hc, hs⟩ := h.block_keep hx' hp.flip ht hn
  exact ⟨Q, hq.flip, hc, fun A ha =>
    ⟨fun hcr => (hs A ha).1 hcr.compl, (hs A ha).2⟩⟩

theorem Shield.start (h : Shield T T' x M N) (hp : IsForestFamilyOff T T' x P) :
    Uncross T T' x P M := by
  rcases h with rfl | ⟨a, b, c, h, hx, -⟩
  · exact ⟨P, hp, le_rfl, by simp [Across]⟩
  obtain ⟨Q, hq, hc, hs⟩ := h.block (Finset.disjoint_left.mp h.disjoint hx) hp.flip
  exact ⟨Q, hq.flip, hc, fun A ha hcr => hs A ha hcr.compl⟩

structure Neighbours (T T' : UnrootedBinaryTree X) (x y : X) : Prop where
  ne : x ≠ y
  sides : ∃ M N, (Covering T x y M N ∧ {x, y} ∈ edgeSplits T' ∧
      Shield T T' x M N ∧ Shield T T' x N M) ∨
    (Covering T x y M ∅ ∧ Covering T' x y N ∅ ∧ Shield T T' x M ∅ ∧ Shield T' T x N M)

theorem Neighbours.maf_eq (h : Neighbours T T' x y) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' := by
  obtain ⟨P, hp, hc⟩ := exists_family_off hd hd'
  refine le_antisymm ?_ (mafNumber_le_of_deletesTo hd hd')
  obtain ⟨M, N, he⟩ := h.sides
  have trivial : ∀ B : Finset X, ¬ Across ∅ B := by simp [Across]
  rcases he with ⟨ht, ht', hM, hN⟩ | ⟨ht, ht', hM, hN⟩
  · obtain ⟨Q, hq, hqp, hmq⟩ := hM.start hp
    obtain ⟨R, hr, hrq, hnr⟩ := hN.cut hq hmq
    have hc' : Covering T' x y ∅ ∅ := by
      refine ⟨by simp [ChainCond], by simp [ChainCond], by simp, by simp, by simp, by simp, ?_⟩
      simpa using ht'
    have := restore_virtual ht hc' h.ne hr (fun A ha => (hnr A ha).symm)
      (fun A _ => ⟨trivial A, trivial A⟩)
    omega
  · obtain ⟨Q, hq, hqp, hmq⟩ := hM.start hp
    obtain ⟨R, hr, hrq, hnr⟩ := hN.cut hq.flip hmq
    have := restore_virtual ht ht' h.ne hr.flip (fun A ha => ⟨(hnr A ha).2, trivial A⟩)
      (fun A ha => ⟨(hnr A ha).1, trivial A⟩)
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
