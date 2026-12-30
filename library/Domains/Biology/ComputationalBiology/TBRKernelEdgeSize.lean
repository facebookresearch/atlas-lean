/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelEdge

/-!
# At most two attachments at a deficient edge

An unmarked restricted edge has cancelling values. If the edge has one attachment,
it cannot be a leaf edge. With two attachments a deficit requires a leaf at one end.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A B D E G H S : Finset X} {x r : X}

theorem TraceEdge.one (h : TraceEdge T T' C A) (hc : (lifts T C A).card ≤ 1) :
    lowEnd T C (C \ A) = (lowEnd T C A)ᶜ := by
  have he := Finset.card_le_one.mp hc _ h.high.1 _ h.low.1
  rw [← he,compl_compl]

theorem TraceEdge.two (h : TraceEdge T T' C A) (hc : (lifts T C A).card = 2) :
    ∃ S ∈ attached T C A, Arms S (lowEnd T C A) (lowEnd T C (C \ A)) := by
  let D := lowEnd T C A
  let G := lowEnd T C (C \ A)
  have hd : LowLift T C A D := h.low
  have hg : HighLift T C A Gᶜ := h.high
  have hne : D ≠ Gᶜ := by
    intro e
    have hh : (lifts T C A).card ≤ 1 := by
      have he : ∀ B ∈ lifts T C A, B = D := fun B hb => Finset.Subset.antisymm
        ((hg.2 B hb).trans e.ge) (hd.2 B hb)
      exact Finset.card_le_one.mpr fun B hb E he' => (he B hb).trans (he E he').symm
    omega
  have hi := hd.2 _ hg.1
  obtain ⟨U,hu,_,hug,hs⟩ := preceding_lift hd.1 hg.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hi,hne⟩)
  have hsub : ({D,Gᶜ} : Finset (Finset X)) ⊆ lifts T C A := by
    simp [Finset.insert_subset_iff,hd.1,hg.1]
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [hc,Finset.card_pair hne])
  rw [← he,Finset.mem_insert,Finset.mem_singleton] at hu
  have heu := hu.resolve_right (Finset.ssubset_iff_subset_ne.mp hug).2
  subst U
  obtain ⟨r,hr,ha⟩ := h.root
  refine ⟨Gᶜ \ D,attached_of_lifts hr ha hd.1 hg.1 hi hs,?_⟩
  change Arms (Gᶜ \ D) D G
  refine ⟨Finset.sdiff_disjoint, Finset.disjoint_left.mpr fun z hz =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1,
    Finset.disjoint_left.mpr fun z hz => Finset.mem_compl.mp (hi hz),?_⟩
  ext z
  simp only [Finset.mem_union,Finset.mem_compl,Finset.mem_sdiff]
  tauto

theorem TraceEdge.bridge (h : TraceEdge T T' C A) (hc : (lifts T C A).card = 2)
    (hc' : (lifts T' C A).card ≤ 1) :
    ∃ S ∈ attached T C A,
      Bridge T T' S (lowEnd T C A) (lowEnd T' C A) (lowEnd T C (C \ A)) := by
  obtain ⟨S,hs,ha⟩ := h.two hc
  exact ⟨S,hs,(mem_attached.mp hs).1.edge,ha,h.aligned,
    by rw [← h.flip.one hc']; exact h.other.aligned⟩

theorem FailedEdge.positive (h : FailedEdge T T' C A) (hX : 9 < Fintype.card X) :
    0 < marks T T' C A := by
  by_contra! he
  unfold marks at he
  have hi := h.deficit
  unfold endValue at hi
  rw [h.one (by omega),h.toTraceEdge.flip.one (by omega),adjusted_reverse hX] at hi
  omega

theorem FailedEdge.one_start (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (hm : marks T T' C A = 1) (hc : (lifts T C A).card = 2)
    (ha : A.card = 1) : False := by
  have hle : (lifts T' C A).card ≤ 1 := by unfold marks at hm; omega
  obtain ⟨S,hs,hb⟩ := h.bridge hc hle
  have hcl : CommonLeaf (lowEnd T C A) (lowEnd T' C A) := by
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp ha
    have hx := Finset.singleton_subset_iff.mp h.sub
    exact ⟨x,lowEnd_singleton T hx,lowEnd_singleton T' hx⟩
  have ht := hb.adjusted_start hX hn hcl
  have hi := h.deficit
  unfold endValue at hi
  rw [h.toTraceEdge.flip.one hle] at hi
  have := edgeBudget_ge T' hs
  omega

theorem FailedEdge.one_nonleaf (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (hm : marks T T' C A = 1) : 1 < A.card := by
  by_contra! ha
  have := h.nonempty.card_pos
  have hcard : A.card = 1 := by omega
  by_cases hc : (lifts T C A).card = 2
  · exact h.one_start hn hX hm hc hcard
  have he : marks T' T C A = 1 := by unfold marks at *; omega
  exact (h.flip hn).one_start hn.flip hX he (by unfold marks at hm; omega) hcard

theorem FailedEdge.sizes (h : FailedEdge T T' C A) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) :
    (marks T T' C A = 1 ∧ 1 < A.card ∧ 1 < (C \ A).card ∧
      (endValue T T' C A < -3 ∨ endValue T T' C (C \ A) < -3) ∧ edgeBudget T T' C A ≤ 7) ∨
    (marks T T' C A = 2 ∧ (A.card = 1 ∨ (C \ A).card = 1) ∧ edgeBudget T T' C A ≤ 14) := by
  have hm := h.positive hX
  have hw := edgeBudget_mark T T' C A
  have hbad := h.deficit
  have hc := h.size
  have h₁ := h.nonempty.card_pos
  have h₂ := h.other.nonempty.card_pos
  have h₃ := Finset.card_sdiff_of_subset h.sub
  have h₄ := h.cost hn hX
  have h₅ := h.other.cost hn hX
  have h₆ := h.leaf hn hX
  have h₇ := h.other.leaf hn hX
  by_cases h₀ : marks T T' C A = 1
  · have ha := h.one_nonleaf hn hX h₀
    have ht : marks T T' C (C \ A) = 1 := by
      unfold marks at h₀ ⊢
      rwa [← card_complement_lifts T h.sub,← card_complement_lifts T' h.sub]
    have hb := h.other.one_nonleaf hn hX ht
    left
    exact ⟨h₀,ha,hb,by omega,by omega⟩
  · right
    omega

end WantedExt.Biology.TBRKernelWanted.Kernel
