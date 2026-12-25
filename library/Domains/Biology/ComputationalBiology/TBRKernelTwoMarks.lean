/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCrossing
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The two ways to mark a leaf twice

The two intervening branches are either one in each tree, or consecutive branches
of a single tree. In both cases the sum of their rates is covered by the allowance
of the leaf edge.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A D E G H L R S : Finset X} {x y z r : X}

theorem adjacent_lifts (hd : D ∈ lifts T C A) (he : E ∈ lifts T C A) (hde : D ⊂ E)
    (hadj : ∀ B ∈ lifts T C A, D ⊆ B → B ⊂ E → B = D) : E \ D ∈ edgeSplits T := by
  obtain ⟨U,hu,hdu,hue,hs⟩ := preceding_lift hd he hde
  rwa [hadj U hu hdu hue] at hs

theorem three_lift_sides (hl : LowLift T C A D) (hh : HighLift T C A E)
    (hc : (lifts T C A).card = 3) : ∃ B ∈ lifts T C A, D ⊂ B ∧ B ⊂ E ∧
      B \ D ∈ edgeSplits T ∧ E \ B ∈ edgeSplits T := by
  have hns : ¬ lifts T C A ⊆ {D,E} := fun hs => by
    have := (Finset.card_le_card hs).trans Finset.card_le_two
    omega
  obtain ⟨B,hB,hne⟩ := Finset.not_subset.mp hns
  rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hne
  have hdb := Finset.ssubset_iff_subset_ne.mpr ⟨hl.2 B hB,Ne.symm hne.1⟩
  have hbe := Finset.ssubset_iff_subset_ne.mpr ⟨hh.2 B hB,hne.2⟩
  have hde := (Finset.ssubset_iff_subset_ne.mp (hdb.trans hbe)).2
  have hsub : ({D,B,E} : Finset (Finset X)) ⊆ lifts T C A := by
    simp [Finset.insert_subset_iff,hl.1,hB,hh.1]
  have eq := Finset.eq_of_subset_of_card_le hsub (by
    rw [hc, Finset.card_insert_of_notMem (by simp [Ne.symm hne.1,hde]),Finset.card_pair hne.2])
  refine ⟨B,hB,hdb,hbe,adjacent_lifts hl.1 hB hdb ?_,adjacent_lifts hB hh.1 hbe ?_⟩
  · intro U hu _ hlt
    rw [← eq, Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with h | h | h
    · exact h
    · exact ((Finset.ssubset_iff_subset_ne.mp hlt).2 h).elim
    · exact (hbe.2 (h ▸ hlt.1)).elim
  · intro U hu hi hlt
    rw [← eq, Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with h | h | h
    · exact (hdb.2 (h ▸ hi)).elim
    · exact h
    · exact ((Finset.ssubset_iff_subset_ne.mp hlt).2 h).elim

theorem allowance_pair (T' : UnrootedBinaryTree X) (hr : R ∈ attached T C A)
    (hs : S ∈ attached T C A) (hne : R ≠ S) : rate T T' R + rate T T' S ≤ allowance T T' C A := by
  have hsub := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
  have := Finset.sum_le_sum_of_subset (f := rate T T') hsub
  rwa [Finset.sum_pair hne] at this

structure DoubleMark (T : UnrootedBinaryTree X) (x : X) (G R S : Finset X) : Prop where
  near : R ∈ edgeSplits T
  far : S ∈ edgeSplits T
  off : x ∉ R
  first : insert x R ∈ edgeSplits T
  arms : Arms S (insert x R) G

theorem TraceEdge.three (h : TraceEdge T T' C {x}) (hc : (lifts T C {x}).card = 3) :
    ∃ R S, DoubleMark T x (lowEnd T C (C \ {x})) R S ∧
      rate T T' R + rate T T' S ≤ allowance T T' C {x} := by
  have hx := Finset.singleton_subset_iff.mp h.sub
  have hl := h.low
  rw [lowEnd_singleton T hx] at hl
  let G := lowEnd T C (C \ {x})
  have hh : HighLift T C {x} Gᶜ := h.high
  obtain ⟨B,hB,hi,hj,hr,hs⟩ := three_lift_sides hl hh hc
  obtain ⟨r,hrC,ha⟩ := h.root
  have he := attached_of_lifts hrC ha hl.1 hB hi.1 hr
  have he' := attached_of_lifts hrC ha hB hh.1 hj.1 hs
  have hdis : Disjoint (B \ {x}) (Gᶜ \ B) :=
    Finset.sdiff_disjoint.symm.mono_left Finset.sdiff_subset
  have hne : B \ {x} ≠ Gᶜ \ B := by
    obtain ⟨z,hz⟩ := nonempty_of_mem_edgeSplits hr
    exact fun e => Finset.disjoint_left.mp hdis hz (e ▸ hz)
  have hb : insert x (B \ {x}) = B := by
    rw [← Finset.singleton_union,Finset.union_sdiff_of_subset hi.1]
  refine ⟨_,_,⟨hr,hs,by simp,?_,?_⟩,allowance_pair T' he he' hne⟩
  · rw [hb]; exact (mem_lifts.mp hB).1
  · rw [hb]
    change Arms (Gᶜ \ B) B G
    refine ⟨Finset.sdiff_disjoint,Finset.disjoint_left.mpr fun _ hz =>
      Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1,
      Finset.disjoint_left.mpr fun _ hz => Finset.mem_compl.mp (hj.1 hz),?_⟩
    ext z
    simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff]
    tauto

theorem Wing.next (h : Wing T G y z L) : insert y Gᶜ ∈ edgeSplits T := by
  rw [h.eq,← flip_step h.first]
  exact compl_mem_edgeSplits (h.middle.mem (Finset.mem_insert_self _ _) h.first)

theorem Wing.cherry (h : Wing T {x}ᶜ y z L) : {x,y} ∈ edgeSplits T := by
  have he := h.next
  rwa [compl_compl,Finset.pair_comm] at he

theorem Arms.join_eq (h : Arms S D G) : Gᶜ = D ∪ S := by
  ext z; rw [h.mem,Finset.mem_union,or_comm]

theorem DoubleMark.covering (h : DoubleMark T x G R S) (hg : Wing T G y z L) :
    Covering T x y R S := by
  have hy := Finset.disjoint_right.mp h.arms.uv hg.left
  have hh := hg.next
  rw [h.arms.join_eq, Finset.insert_union, Finset.insert_comm y x] at hh
  exact ⟨fun _ _ => h.near,fun _ _ => h.far,h.off,
    Finset.disjoint_right.mp h.arms.du (Finset.mem_insert_self _ _),
    fun e => hy (Finset.mem_insert_of_mem e),Finset.disjoint_right.mp h.arms.dv hg.left,hh⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
