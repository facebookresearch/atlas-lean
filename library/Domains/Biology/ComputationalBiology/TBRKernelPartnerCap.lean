/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPartner

/-!
# An exposed cherry next to a protected end

After the deletion and the cut at the barrier, the partner of a singleton is a
virtual cherry neighbour in both trees. Merging those parts pays for the deletion.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {x d a b y : X} {P : Finset (Finset X)} {A M N : Finset X}

theorem IsForestFamilyOff.switch (hp : IsForestFamilyOff T T' x P) (hs : {d} ∈ P) :
    IsForestFamilyOff T T' d (insert {x} (P.erase {d})) := by
  have hdx : d ≠ x := fun he => hp.notMem _ hs (by simp [he])
  have mem : ∀ {B}, B ∈ insert {x} (P.erase {d}) ↔ B = {x} ∨ B ≠ {d} ∧ B ∈ P := by simp
  have one : ∀ B ∈ P, Separates T {x} B ∧ Separates T' {x} B := by
    intro B hb
    have hi : B ⊆ ({x} : Finset X)ᶜ := fun z hz => Finset.mem_compl.mpr fun he =>
      hp.notMem B hb (Finset.mem_singleton.mp he ▸ hz)
    exact ⟨⟨_,singleton_mem_edgeSplits T x,le_rfl,hi⟩,⟨_,singleton_mem_edgeSplits T' x,le_rfl,hi⟩⟩
  have sep : ∀ B ∈ insert {x} (P.erase {d}), ∀ D ∈ insert {x} (P.erase {d}), B ≠ D →
      Separates T B D ∧ Separates T' B D := by
    intro B hb D hd hne
    rcases mem.mp hb with rfl | ⟨-,hb⟩ <;> rcases mem.mp hd with rfl | ⟨-,hd⟩
    · exact (hne rfl).elim
    · exact one D hd
    · exact (one B hb).imp Separates.symm Separates.symm
    · exact hp.sep _ hb _ hd hne
  refine ⟨fun _ hb _ hd hne => separates_disjoint (sep _ hb _ hd hne).1, ?_, ?_, ?_, ?_, sep⟩
  · intro z hz
    by_cases he : z = x
    · exact ⟨{x}, by simp, by simp [he]⟩
    obtain ⟨B,hb,hm⟩ := hp.cover z he
    exact ⟨B,mem.mpr (.inr ⟨fun e => hz (Finset.mem_singleton.mp (e ▸ hm)),hb⟩),hm⟩
  · intro B hb hm
    rcases mem.mp hb with rfl | ⟨hne,hb⟩
    · exact hdx (Finset.mem_singleton.mp hm)
    · exact hne (hp.eq_of_mem hb hs hm (Finset.mem_singleton_self _))
  · intro B hb
    rcases mem.mp hb with rfl | ⟨-,hb⟩
    · simp
    · exact hp.ne _ hb
  · intro B hb
    rcases mem.mp hb with rfl | ⟨-,hb⟩
    · exact pairsAgree_of_card_le_three (by simp)
    · exact hp.agree _ hb

theorem Covering.partner (h : Covering T d y M N) (hp : IsForestFamilyOff T T' x P)
    (hs : {d} ∈ P) (hn : ∀ B ∈ P, ¬ Across M B ∧ ¬ Across N B)
    (ha : A ∈ P) (hy : y ∈ A) (hdy : d ≠ y) :
    VirtualCherry T d y A (insert d (insert y (M ∪ N))) ∧
      ∀ B ∈ P, B ≠ A → B ≠ {d} → Separates T (insert d A) B := by
  have hi : ∀ B ∈ P, B ≠ {d} → B ∈ insert {x} (P.erase {d}) := fun B hb he =>
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hb⟩)
  have hn' : ∀ B ∈ insert {x} (P.erase {d}), ¬ Across M B ∧ ¬ Across N B := by
    intro B hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have hh : ∀ S : Finset X, ¬ Across S {x} := by
        rintro S ⟨⟨z,hz⟩,hh⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hz
        exact hh (Finset.singleton_subset_iff.mpr (hz.1 ▸ hz.2))
      exact ⟨hh _, hh _⟩
    · exact hn B (Finset.mem_of_mem_erase hb)
  have hne : A ≠ {d} := fun e => hdy (Finset.mem_singleton.mp (e ▸ hy)).symm
  have hc := h.certify (hp.switch hs) hn' (hi A ha hne) hy
  exact ⟨hc.1, fun B hb hne hne' => hc.2 B (hi B hb hne') hne⟩

structure Partner (T T' : UnrootedBinaryTree X) (x d a b y : X) (M N : Finset X) : Prop where
  front : RouteEnd T T' x d a b
  ne : d ≠ y
  left : Covering T d y M ∅
  right : Covering T' d y N {x}
  free : (FreeSide T T' x M ∧ N = ∅) ∨ (FreeSide T' T x N ∧ M = ∅)

theorem Partner.maf_eq (h : Partner T T' x d a b y M N) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' + 1 := by
  apply h.front.reduce hd hd'
  intro _ _ _ _ _ _ _ _ _ P hp _ hs
  have he : ∃ Q, IsForestFamilyOff T T' x Q ∧ Q.card ≤ P.card ∧ {d} ∈ Q ∧
      ∀ B ∈ Q, ¬ Across M B ∧ ¬ Across N B := by
    rcases h.free with ⟨hf,rfl⟩ | ⟨hf,rfl⟩
    · obtain ⟨Q,hq,hc,hs',hn⟩ := hf.keep hp h.left.xm hs
      exact ⟨Q,hq,hc,hs',fun B hb => ⟨hn B hb,by simp [Across]⟩⟩
    · obtain ⟨Q,hq,hc,hs',hn⟩ := hf.keep hp.flip h.right.xm hs
      exact ⟨Q,hq.flip,hc,hs',fun B hb => ⟨by simp [Across],hn B hb⟩⟩
  obtain ⟨Q,hq,hc,hs',hn⟩ := he
  obtain ⟨A,ha,hy⟩ := hq.cover y (by simpa using h.right.yn)
  have hna : d ∉ A := fun hh => h.ne (Finset.mem_singleton.mp
    (hq.eq_of_mem ha hs' hh (Finset.mem_singleton_self _) ▸ hy)).symm
  obtain ⟨hl,hl'⟩ := h.left.partner hq hs' (fun B hb => ⟨(hn B hb).1,by simp [Across]⟩) ha hy h.ne
  obtain ⟨hr,hr'⟩ := h.right.partner hq.flip hs' (fun B hb => ⟨(hn B hb).2,by
    simp [Across,hq.notMem B hb]⟩) ha hy h.ne
  exact (hq.merge hd hd' hs' ha hna (hl.agree hr hy hna (hq.agree _ ha))
    (fun B hb h₁ h₂ => ⟨hl' B hb h₁ h₂,hr' B hb h₁ h₂⟩)).trans hc

end WantedExt.Biology.TBRKernelWanted.Kernel
