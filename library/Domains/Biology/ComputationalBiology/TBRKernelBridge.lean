/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSlopeLeaf
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The remaining local tests for a signed flow

At an attachment the two arms are complementary in one tree. The common leaf identity
handles an arm consisting only of the same singleton in both trees. For the other arms,
a negative balance needs a costly end and a side whose rate is at most three.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S D E F G : Finset X}

structure Bridge (T T' : UnrootedBinaryTree X) (S D F G : Finset X) : Prop where
  side : S ∈ edgeSplits T
  arms : Arms S D G
  first : Aligned T T' D F
  second : Aligned T T' G Fᶜ

theorem Bridge.swap (h : Bridge T T' S D F G) : Bridge T T' S G Fᶜ D :=
  ⟨h.side, h.arms.swap, h.second, by simpa using h.first⟩

theorem Bridge.start (h : Bridge T T' S D F G) (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (hc : CommonLeaf D F) :
    -6 ≤ value T T' D F + value T T' G Fᶜ + rate T T' S := by
  obtain ⟨x, rfl, rfl⟩ := hc
  have he : Gᶜ = insert x S := by
    ext z
    rw [h.arms.mem, Finset.mem_singleton, Finset.mem_insert, or_comm]
  have hv := value_attachment hn hX (he ▸ h.second.compl.left) h.side
    (Finset.disjoint_singleton_right.mp h.arms.du)
  rw [← he, ← compl_compl ({x} : Finset X), value_reverse, compl_compl] at hv
  omega

def BridgeOK (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ S D F G, Bridge T T' S D F G → ¬ CommonLeaf D F → ¬ CommonLeaf G Fᶜ →
    (Burden T T' D F ∨ Burden T' T F D) → rate T T' S ≤ 3 →
    value T T' D F < -3 → -6 ≤ value T T' D F + value T T' G Fᶜ + rate T T' S

theorem Bridge.bound (h : Bridge T T' S D F G) (hX : 5 < Fintype.card X)
    (hn : BasicReduced T T') (hb : BridgeOK T T') :
    -6 ≤ value T T' D F + value T T' G Fᶜ + rate T T' S := by
  by_cases hc : CommonLeaf D F
  · exact h.start hX hn hc
  by_cases hc' : CommonLeaf G Fᶜ
  · have := h.swap.start hX hn hc'
    rw [compl_compl] at this
    omega
  by_contra! hbad
  have h₁ := value_low hX hn h.first hc
  have h₂ := value_low hX hn h.second hc'
  have hd : -5 ≤ value T T' D F := by
    by_cases he : value T T' D F < -3
    · exact (h₁ he).1
    · omega
  have hg : -5 ≤ value T T' G Fᶜ := by
    by_cases he : value T T' G Fᶜ < -3
    · exact (h₂ he).1
    · omega
  have hr : rate T T' S ≤ 3 := by omega
  by_cases he : value T T' D F < -3
  · exact hbad.not_ge (hb _ _ _ _ h hc hc' (h₁ he).2.1 hr he)
  have he' : value T T' G Fᶜ < -3 := by omega
  have hh := hb _ _ _ _ h.swap hc' (by simpa using hc) (h₂ he').2.1 hr he'
  rw [compl_compl] at hh
  omega

theorem slope_of_bridge (hX : 5 < Fintype.card X) (hn : BasicReduced T T')
    (hb : BridgeOK T T') : Slope T T' (value T T') := by
  intro D E F hd he hde hs
  have ha : Arms (E \ D) D Eᶜ := by
    refine ⟨Finset.sdiff_disjoint, Finset.disjoint_left.mpr fun _ h h' =>
      Finset.mem_compl.mp h' (Finset.mem_sdiff.mp h).1,
      Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h' (hde.1 h), ?_⟩
    ext z
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  have h : Bridge T T' (E \ D) D F Eᶜ := ⟨hs, ha, hd, he.compl⟩
  have hh := h.bound hX hn hb
  rw [value_reverse] at hh
  omega

theorem balanced_of_local (hX : 5 < Fintype.card X) (hn : Tight T T')
    (hj : NoDoubleCost T T') (hj' : NoDoubleCost T' T) (hb : BridgeOK T T')
    (hb' : BridgeOK T' T) {C : Finset X} (hc : 1 < C.card) (hag : PairsAgree T T' C) :
    Balanced T T' C :=
  (value_flow hn hX hj hj' (slope_of_bridge hX hn.toBasicReduced hb)
    (slope_of_bridge hX hn.toBasicReduced.flip hb')).balanced hc hag

end WantedExt.Biology.TBRKernelWanted.Kernel
