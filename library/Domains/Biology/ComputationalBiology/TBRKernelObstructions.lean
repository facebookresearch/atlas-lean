/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelEdgeSize

/-!
# Two local obstructions to the edge inequalities

A deficient interior edge has exactly one attachment, of rate less than two. There
are at least two common leaves on both sides of that attachment and a pair at one
end. A deficient leaf edge has two attachments and two common leaves on the far side.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A B D E G H S : Finset X} {x r : X}

theorem TraceEdge.run (h : TraceEdge T T' C A) (hn : BasicReduced T T') (hc : 1 < A.card)
    (hl : endValue T T' C A < -1) :
    ∃ n, Run T T' (lowEnd T C A) (lowEnd T' C A) (n + 2) := by
  unfold endValue at hl
  have hh := adjusted_cases h.aligned hn
  obtain ⟨L,M,n,hs⟩ := h.aligned.strip
  match n with
  | 0 => have := value_no_run hn h.aligned hs; omega
  | 1 =>
    have ht : Thin (lowEnd T C A) (lowEnd T' C A) 1 :=
      ⟨rfl, hc.trans_le h.many, hc.trans_le h.flip.many⟩
    have := value_thin hn h.aligned hs ht
    omega
  | n+2 => exact ⟨n,hs.run⟩

def Cheap (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop :=
  Heavy T T' Sᶜ ∨ ∃ x, S = {x} ∧ EndAt T' T x

def InteriorOK (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ S D F G, Bridge T T' S D F G → Cheap T T' S →
    (PairArm T T' D F ∨ PairArm T' T F D) →
    ∀ n, Run T T' G Fᶜ (n + 2) → False

def LeafOK (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ C x, FailedEdge T T' C {x} → marks T T' C {x} = 2 →
    edgeBudget T T' C {x} ≤ 14 →
    ∀ n, Run T T' (lowEnd T C (C \ {x})) (lowEnd T' C (C \ {x})) (n + 2) → False

theorem FailedEdge.interior (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (ho : InteriorOK T T') (hm : marks T T' C A = 1)
    (hc : (lifts T C A).card = 2) (hl : endValue T T' C A < -3) : False := by
  have hc' : (lifts T' C A).card ≤ 1 := by unfold marks at hm; omega
  obtain ⟨S,hs,hb⟩ := h.bridge hc hc'
  have ha := h.one_nonleaf hn hX hm
  have hm' : marks T T' C (C \ A) = 1 := by
    unfold marks at hm ⊢
    rwa [← card_complement_lifts T h.sub,← card_complement_lifts T' h.sub]
  have hg := h.other.one_nonleaf hn hX hm'
  have hpair := h.pair hn hX ha hl
  have h₁ := hpair.1
  have h₂ := h.other.cost hn hX hg
  have h₃ := h.deficit
  have h₄ := edgeBudget_ge T' hs
  have hsize : 2 < Sᶜ.card := by
    rw [← hb.arms.union, Finset.card_union_of_disjoint hb.arms.uv]
    have := h.many
    have := h.other.many
    omega
  have hlow : Cheap T T' S := rate_short (by omega) (by omega) hsize
  obtain ⟨n,hr⟩ := h.other.run hn hg (by omega)
  rw [h.toTraceEdge.flip.one hc'] at hr
  exact ho _ _ _ _ hb hlow hpair.2.2 n hr

theorem FailedEdge.one_mark (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (ho : InteriorOK T T') (ho' : InteriorOK T' T)
    (hm : marks T T' C A = 1) (hl : endValue T T' C A < -3) : False := by
  by_cases hc : (lifts T C A).card = 2
  · exact h.interior hn hX ho hm hc hl
  have hm' : marks T' T C A = 1 := by unfold marks at *; omega
  exact (h.flip hn).interior hn.flip hX ho' hm' (by unfold marks at hm; omega)
    (by unfold endValue; rw [adjusted_flip h.aligned hn]; exact hl)

theorem FailedEdge.two_marks (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (ho : LeafOK T T') (hm : marks T T' C A = 2)
    (hw : edgeBudget T T' C A ≤ 14) (hc : A.card = 1) : False := by
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
  have hB : 1 < (C \ {x}).card := by
    rw [Finset.card_sdiff_of_subset h.sub,Finset.card_singleton]
    have := h.size
    omega
  have hi := h.leaf hn hX (Finset.card_singleton _)
  have := h.deficit
  have := edgeBudget_mark T T' C {x}
  obtain ⟨n,hr⟩ := h.other.run hn hB (by omega)
  exact ho C x h hm hw n hr

theorem balanced_of_obstructions (hn : NoRally T T') (hX : 9 < Fintype.card X)
    (hi : InteriorOK T T') (hi' : InteriorOK T' T) (hl : LeafOK T T')
    (hc : 2 < C.card) (hag : PairsAgree T T' C) : Balanced T T' C := by
  by_contra hb
  obtain ⟨A,h⟩ := exists_failed_edge hn hX hc hag hb
  have hmark : marks T T' C (C \ A) = marks T T' C A := by
    unfold marks
    rw [card_complement_lifts T h.sub,card_complement_lifts T' h.sub]
  rcases h.sizes hn.toBasicReduced hX with ⟨hm,-,-,he,-⟩ | ⟨hm,he,hw⟩
  · rcases he with he | he
    · exact h.one_mark hn.toBasicReduced hX hi hi' hm he
    · exact h.other.one_mark hn.toBasicReduced hX hi hi' (hmark.trans hm) he
  · rcases he with he | he
    · exact h.two_marks hn.toBasicReduced hX hl hm hw he
    · exact h.other.two_marks hn.toBasicReduced hX hl (hmark.trans hm)
        (by rw [edgeBudget_compl _ _ h.sub]; exact hw) he

end WantedExt.Biology.TBRKernelWanted.Kernel
