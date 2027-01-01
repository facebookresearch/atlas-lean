/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelMixedBound

/-!
# Testing only the extremal lifts of an edge

The attachment inequality is needed only between the smallest lifts of opposite
traces. At each end either both lifts are the same singleton, or both have at least
two leaves. In the latter case the only cost above three comes from a pair.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A B D E G H S : Finset X} {x r : X}

noncomputable def endValue (T T' : UnrootedBinaryTree X) (C A : Finset X) : ℤ :=
  adjusted T T' (lowEnd T C A) (lowEnd T' C A)

structure TraceEdge (T T' : UnrootedBinaryTree X) (C A : Finset X) : Prop where
  root : ∃ r ∈ C, A ∈ traces T r C
  agree : PairsAgree T T' C
  size : 2 < C.card

structure FailedEdge (T T' : UnrootedBinaryTree X) (C A : Finset X) : Prop
    extends TraceEdge T T' C A where
  deficit : endValue T T' C A + endValue T T' C (C \ A) + edgeBudget T T' C A < 0

theorem exists_failed_edge (hn : NoRally T T') (hX : 9 < Fintype.card X) (hc : 2 < C.card)
    (hag : PairsAgree T T' C) (hb : ¬ Balanced T T' C) : ∃ A, FailedEdge T T' C A := by
  by_contra he
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hc' : 1 < C.card := by omega
  apply hb
  suffices Allocation T T' C r (Flow.potential T T' C (adjusted T T')) from
    this.balanced hr hc' hag
  refine allocation_of_local hr hc' hag ?_ ?_ ?_
  · intro z
    rw [adjusted_reverse hX,adjusted_single hn.toBasicReduced hX]
    decide
  · intro D E U M V N hd hu hv hl hr
    have hj : Junction T T' D E U M V N := ⟨hd,hu,hv,hl,hr⟩
    exact hj.adjusted_join hn.toNoPockets hX (mixed_of_no_rally hn hX)
      (mixed_of_no_rally hn.flip hX)
  · intro A ha
    have hh : ¬ endValue T T' C A + endValue T T' C (C \ A) + edgeBudget T T' C A < 0 :=
      fun h => he ⟨A,⟨⟨⟨r,hr,ha⟩,hag,hc⟩,h⟩⟩
    unfold endValue at hh
    unfold Flow.potential
    rw [adjusted_reverse hX,adjusted_reverse hX]
    omega

theorem TraceEdge.flip (h : TraceEdge T T' C A) : TraceEdge T' T C A := by
  obtain ⟨r,hr,ha⟩ := h.root
  exact ⟨⟨r,hr,h.agree.traces_eq hr ▸ ha⟩,h.agree.symm,h.size⟩

theorem TraceEdge.sub (h : TraceEdge T T' C A) : A ⊆ C := by
  obtain ⟨r,hr,ha⟩ := h.root
  exact ((mem_traces hr).mp ha).2.1

theorem TraceEdge.nonempty (h : TraceEdge T T' C A) : A.Nonempty := by
  obtain ⟨r,hr,ha⟩ := h.root
  exact ((mem_traces hr).mp ha).1

theorem TraceEdge.other (h : TraceEdge T T' C A) : TraceEdge T T' C (C \ A) := by
  obtain ⟨r,hr,ha⟩ := h.root
  obtain ⟨⟨a,hm⟩,hs,hn,hsep⟩ := (mem_traces hr).mp ha
  exact ⟨⟨a,hs hm,(mem_traces (hs hm)).mpr ⟨⟨r,Finset.mem_sdiff.mpr ⟨hr,hn⟩⟩,Finset.sdiff_subset,
    fun e => (Finset.mem_sdiff.mp e).2 hm,by rw [Finset.sdiff_sdiff_eq_self hs]; exact hsep.symm⟩⟩,
    h.agree,h.size⟩

theorem TraceEdge.low (h : TraceEdge T T' C A) : LowLift T C A (lowEnd T C A) := by
  obtain ⟨r,hr,ha⟩ := h.root
  exact lowEnd_exists T hr ha

theorem TraceEdge.high (h : TraceEdge T T' C A) : HighLift T C A (lowEnd T C (C \ A))ᶜ :=
  low_complement h.sub h.other.low

theorem TraceEdge.aligned (h : TraceEdge T T' C A) :
    Aligned T T' (lowEnd T C A) (lowEnd T' C A) := by
  obtain ⟨r,hr,ha⟩ := h.root
  exact aligned_lifts hr ha h.low.1 h.flip.low.1

theorem TraceEdge.many (h : TraceEdge T T' C A) : A.card ≤ (lowEnd T C A).card := by
  have he : lowEnd T C A ∩ C = A := (mem_lifts.mp h.low.1).2
  have hi : A ⊆ lowEnd T C A := he.ge.trans Finset.inter_subset_left
  exact Finset.card_le_card hi

theorem FailedEdge.other (h : FailedEdge T T' C A) : FailedEdge T T' C (C \ A) := by
  refine ⟨h.toTraceEdge.other,?_⟩
  rw [Finset.sdiff_sdiff_eq_self h.sub,edgeBudget_compl _ _ h.sub,add_comm (endValue _ _ _ _)]
  exact h.deficit

theorem FailedEdge.flip (h : FailedEdge T T' C A) (hn : BasicReduced T T') :
    FailedEdge T' T C A := by
  refine ⟨h.toTraceEdge.flip,?_⟩
  unfold endValue
  rw [adjusted_flip h.aligned hn,adjusted_flip h.toTraceEdge.other.aligned hn]
  have hi := h.deficit
  unfold endValue at hi
  unfold edgeBudget marks at hi ⊢
  omega

theorem TraceEdge.leaf (h : TraceEdge T T' C A) (hn : BasicReduced T T') (hX : 9 < Fintype.card X)
    (hc : A.card = 1) : endValue T T' C A = -11 := by
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
  have hx := Finset.singleton_subset_iff.mp h.sub
  rw [endValue,lowEnd_singleton T hx,lowEnd_singleton T' hx,adjusted_single hn hX]

theorem TraceEdge.pair (h : TraceEdge T T' C A) (hn : BasicReduced T T') (hX : 9 < Fintype.card X)
    (hc : 1 < A.card) (hl : endValue T T' C A < -3) :
    -4 ≤ endValue T T' C A ∧ A.card = 2 ∧
      (PairArm T T' (lowEnd T C A) (lowEnd T' C A) ∨
       PairArm T' T (lowEnd T' C A) (lowEnd T C A)) := by
  have hd := h.many
  have he := h.flip.many
  have aux : ∀ {W W' : UnrootedBinaryTree X} {D E : Finset X},
      A.card ≤ D.card → Burden W W' D E → PairArm W W' D E := by
    intro W W' D E hsize hb
    rcases hb.cases with ⟨_,_,rfl,-⟩ | ⟨_,_,_,_,rfl,-⟩ | hp
    · rw [Finset.card_singleton] at hsize; omega
    · rw [Finset.card_singleton] at hsize; omega
    · exact hp
  have hnl : ¬ CommonLeaf (lowEnd T C A) (lowEnd T' C A) := by
    rintro ⟨z,hz,-⟩; rw [hz,Finset.card_singleton] at hd; omega
  unfold endValue at hl ⊢
  have := adjusted_cases h.aligned hn
  rcases (value_low (by omega) hn h.aligned hnl (by omega)).2.1 with hb | hb
  · have hp := aux hd hb
    have := hp.bound (by omega) hn h.aligned
    have := hp.size.1
    exact ⟨by omega,by omega,.inl hp⟩
  · have hp := aux he hb
    have hh := hp.bound (by omega) hn.flip h.aligned.flip
    rw [value_flip h.aligned hn] at hh
    have := hp.size.1
    exact ⟨by omega,by omega,.inr hp⟩

theorem TraceEdge.cost (h : TraceEdge T T' C A) (hn : BasicReduced T T') (hX : 9 < Fintype.card X)
    (hc : 1 < A.card) : -4 ≤ endValue T T' C A := by
  by_cases hl : endValue T T' C A < -3
  · exact (h.pair hn hX hc hl).1
  · omega

end WantedExt.Biology.TBRKernelWanted.Kernel
