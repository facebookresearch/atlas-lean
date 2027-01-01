/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSameMarks

/-!
# Balance on all leaf edges

For two consecutive attachments a deficit either makes both branches cheap or
makes one branch cheap and the far end a pair. Together with the case of marks
in different trees this settles the last possible deficit of a restricted edge.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C G R S L : Finset X} {x y z : X} {n : ℕ}

theorem DoubleMark.many (h : DoubleMark T x G R S) (hg : Wing T G y z L) :
    2 < Rᶜ.card ∧ 2 < Sᶜ.card := by
  have hx : x ∉ G := Finset.disjoint_left.mp h.arms.uv (Finset.mem_insert_self _ _)
  have hi : 2 < (insert x G).card := by
    rw [Finset.card_insert_of_notMem hx]; have := hg.size; omega
  have h₁ : insert x G ⊆ Rᶜ := Finset.insert_subset (Finset.mem_compl.mpr h.off)
    (fun _ hm => Finset.mem_compl.mpr fun e => Finset.disjoint_right.mp h.arms.uv hm
      (Finset.mem_insert_of_mem e))
  have h₂ : insert x G ⊆ Sᶜ := Finset.insert_subset (h.arms.left (Finset.mem_insert_self _ _))
    h.arms.right
  exact ⟨hi.trans_le (Finset.card_le_card h₁),hi.trans_le (Finset.card_le_card h₂)⟩

theorem FailedEdge.same_marks (h : FailedEdge T T' C {x}) (hn : NoRally T T')
    (hX : 9 < Fintype.card X) (hm : marks T T' C {x} = 2) (hc : (lifts T C {x}).card = 3)
    (hr : Run T T' (lowEnd T C (C \ {x})) (lowEnd T' C (C \ {x})) (n + 2)) : False := by
  have hx := Finset.singleton_subset_iff.mp h.sub
  have hc' : (lifts T' C {x}).card ≤ 1 := by unfold marks at hm; omega
  have he := h.toTraceEdge.flip.one hc'
  rw [lowEnd_singleton T' hx] at he
  have hsize : 1 < (C \ {x}).card := by
    rw [Finset.card_sdiff_of_subset h.sub,Finset.card_singleton]
    have := h.size
    omega
  obtain ⟨R,S,hs,hw⟩ := h.three hc
  have hal := h.other.aligned
  obtain ⟨y,z,L,M,hg,hh⟩ := hr.wings hal.left hal.right
  rw [he] at hh
  obtain ⟨h₁,h₂⟩ := hs.many hg
  have hbad := h.deficit
  unfold edgeBudget at hbad
  have := h.leaf hn.toBasicReduced hX (Finset.card_singleton _)
  by_cases hv : endValue T T' C (C \ {x}) < -3
  · obtain ⟨hd,_,hp⟩ := h.other.pair hn.toBasicReduced hX hsize hv
    rw [he] at hp
    rcases hp with hp | hp
    · have hl : rate T T' R < 2 ∨ rate T T' S < 2 := by omega
      exact hs.no_pair hg hh.cherry hn hX hp
        (hl.imp (fun h => rate_short (by omega) h h₁) (fun h => rate_short (by omega) h h₂))
    · have hc := hp.size.1
      rw [Finset.card_compl,Finset.card_singleton] at hc
      omega
  exact hs.no_cheap hg hh.cherry hn hX (rate_short (by omega) (by omega) h₁)
    (rate_short (by omega) (by omega) h₂)

theorem leaf_ok (hn : NoRally T T') (hX : 9 < Fintype.card X) : LeafOK T T' := by
  intro C x h hm _ n hr
  have hc : (lifts T C {x}).card = 3 ∨ (lifts T' C {x}).card = 3 ∨
      (lifts T C {x}).card = 2 ∧ (lifts T' C {x}).card = 2 := by
    unfold marks at hm; omega
  rcases hc with hc | hc | ⟨hc,hc'⟩
  · exact h.same_marks hn hX hm hc hr
  · have hm' : marks T' T C {x} = 2 := by unfold marks at hm ⊢; omega
    exact (h.flip hn.toBasicReduced).same_marks hn.flip hX hm' hc hr.flip
  · exact h.split_marks hn hX hm hc hc' hr

theorem balanced_large (hn : NoRally T T') (hX : 9 < Fintype.card X)
    (hc : 2 < C.card) (hag : PairsAgree T T' C) : Balanced T T' C :=
  balanced_of_obstructions hn hX (interior_ok hn hX) (interior_ok hn.flip hX) (leaf_ok hn hX) hc hag

end WantedExt.Biology.TBRKernelWanted.Kernel
