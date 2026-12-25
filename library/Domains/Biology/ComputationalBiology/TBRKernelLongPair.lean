/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelAdjusted

/-!
# The cost of a pair beside a protected end

A pair opposite a protected end can escape the shadow rule only if its far leaf
lies in the protecting triple. Then the long side of the pair has at most five leaves.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N R K : Finset X} {x d a b c : X}

theorem Arms.card (h : Arms D U V) : D.card + U.card + V.card = Fintype.card X := by
  have hh := congrArg Finset.card h.union
  rw [Finset.card_union_of_disjoint h.uv,Finset.card_compl] at hh
  have := Finset.card_le_univ D
  omega

theorem PairArm.tail (h : Front T T' d x a b {x,d} M) (hm : M ∈ edgeSplits T')
    (hk : K ∈ edgeSplits T') (hc : K.card = 3) (hcm : c ∉ M) (hck : c ∉ K)
    (hkx : x ∉ K) (hkd : d ∉ K) (ha : a ∈ K) : M.card ≤ 5 := by
  obtain ⟨L, _, haL, _, _, hl, hg, he⟩ := PairArm.reverse h
  have hxa : x ∈ M := by rw [← he]; simp
  have haa : a ∈ M := by rw [← he]; simp
  have hi := split_include (T := T') (fun _ _ => hm) (fun _ _ => hk) haa ha hxa hkx hcm hck
  have hs : K ⊆ insert a (insert b L) := by
    intro z hz
    have hzM := hi hz
    rw [← he] at hzM
    exact (Finset.mem_insert.mp ((Finset.mem_insert.mp hzM).resolve_left
      (fun e => hkd (e ▸ hz)))).resolve_left (fun e => hkx (e ▸ hz))
  have hc' : c ∉ insert a (insert b L) := by
    intro e
    apply hcm
    rw [← he]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e)
  have heq := end_of_split hl (fun _ _ => hk) hs haL ha hc' (by omega)
  rw [← he,heq]
  have := Finset.card_insert_le d (insert x K)
  have := Finset.card_insert_le x K
  omega

theorem Junction.long_pair (h : Junction T T' D E U M V N) (hn : NoShadows T T')
    (hl : Capped T' T E D) (hp : PairArm T T' U M) : M.card ≤ 5 := by
  obtain ⟨c,R,rfl,rfl,hc,hr⟩ := hl
  obtain ⟨d,x,a,b,hp,rfl⟩ := hp
  have hcm : c ∉ M := Finset.disjoint_singleton_left.mp h.right.du
  have hdis : Disjoint R {x,d} := h.left.du.mono_left (Finset.subset_insert _ _)
  have hedge := hr.split.1
  obtain ⟨p,q,r,hg⟩ := hr
  by_cases ha : a ∈ ({r,q,p} : Finset X)
  · have hk := Heavy.inside hg
    have hcard : ({r,q,p} : Finset X).card = 3 := by
      have hq := hg.nb
      have hr := hg.nc
      simp only [Finset.mem_insert,not_or] at hq hr
      simp [hq.1,hr.1,hr.2.1]
    exact PairArm.tail hp h.first.right hg.triple hcard hcm (fun e => hc (hk e))
      (fun e => Finset.disjoint_left.mp hdis (hk e) (by simp))
      (fun e => Finset.disjoint_left.mp hdis (hk e) (by simp)) ha
  have hed : {c,d,x} ∪ R ∈ edgeSplits T := by
    have ht := h.left.edge h.second.left
    rwa [Finset.pair_comm d x, Finset.insert_union, Finset.union_comm _ R, ← Finset.insert_union]
  have hed' : insert c M ∪ ∅ ∈ edgeSplits T' := by
    simpa only [Finset.union_empty, Finset.singleton_union] using h.right.edge h.second.right
  exact (PairArm.rule hp hn (R := R) (S := ∅) (fun _ _ => hedge) (by simp [ChainCond])
    (.inl ⟨⟨p,q,r,hg,ha⟩,rfl⟩) hcm (by rw [Finset.pair_comm d x]; simp [hc,hdis]) (by simp)
    hed hed').elim

theorem Junction.cap_pair_value (h : Junction T T' D E U M V N) (hn : NoShadows T T')
    (hX : 9 < Fintype.card X) (hl : Capped T' T E D) (hp : PairArm T T' U M) :
    0 ≤ adjusted T T' V N := by
  refine (h.pair_capped_opposite hn hl hp).trans (adjusted_zero h.second hn.toBasicReduced ?_)
  intro hs
  have := h.long_pair hn hl hp
  have := h.right.card
  have := hs.right
  obtain ⟨d,_,rfl,-⟩ := hl
  rw [Finset.card_singleton] at *
  omega

theorem Junction.adjusted_leaf (h : Junction T T' D E U M V N) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (hc : CommonLeaf D E) :
    adjusted T T' D E + adjusted T T' U M + adjusted T T' V N = -9 := by
  obtain ⟨x,rfl,rfl⟩ := hc
  have aux : ∀ {A B C G : Finset X}, Junction T T' {x} {x} A B C G →
      adjusted T T' C G = value T T' C G := by
    intro A B C G hh
    have he : Cᶜ = insert x A := by ext z; rw [hh.left.mem,Finset.mem_singleton,Finset.mem_insert]
    have he' : Gᶜ = insert x B := by ext z; rw [hh.right.mem,Finset.mem_singleton,Finset.mem_insert]
    have ht : Tip T T' Cᶜ Gᶜ x := by
      rw [he,he']
      refine ⟨by simp,by simp,?_,?_⟩
      · rw [Finset.erase_insert (Finset.disjoint_singleton_left.mp hh.left.du)]
        exact fun _ _ => hh.first.left
      · rw [Finset.erase_insert (Finset.disjoint_singleton_left.mp hh.right.du)]
        exact fun _ _ => hh.first.right
    have hv := adjusted_tip ht
    rw [adjusted_reverse hX,value_reverse] at hv
    omega
  rw [aux h,aux h.swap,adjusted_tip (x := x) (by simp [Tip,ChainCond])]
  exact h.leaf hn (by omega) ⟨x,rfl,rfl⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
