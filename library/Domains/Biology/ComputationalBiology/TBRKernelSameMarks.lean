/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLeafPartner
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Two successive branches at a leaf

At the unmarked end the leaf and its first neighbour form a cherry. If both
branches have low rates, either two barriers protect the cherry, or a route
through one cherry leaf lets us recover it on deleting a singleton branch.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {G R S L M K : Finset X} {x y z r s a b : X}

theorem Covering.exchange_sides (h : Covering T x y R S) : Covering T x y S R :=
  ⟨h.n,h.m,h.xn,h.xm,h.yn,h.ym,by rw [Finset.union_comm]; exact h.edge⟩

theorem Covering.exchange_leaves (h : Covering T x y R S) : Covering T y x R S :=
  ⟨h.m,h.n,h.ym,h.yn,h.xm,h.xn,by rw [Finset.insert_comm y x]; exact h.edge⟩

theorem DoubleMark.apart (h : DoubleMark T x G R S) : Disjoint R S :=
  h.arms.du.symm.mono_left (Finset.subset_insert _ _)

theorem DoubleMark.no_cheap (h : DoubleMark T x G R S) (hg : Wing T G y z L)
    (hc : {x,y} ∈ edgeSplits T') (hn : NoRally T T') (hX : 9 < Fintype.card X)
    (hr : Cheap T T' R) (hs : Cheap T T' S) : False := by
  have hv := h.covering hg
  have hxy := h.xy hg
  have hd := h.apart
  rcases hr with hr | ⟨r,rfl,a,b,hp⟩ <;> rcases hs with hs | ⟨s,rfl,c,d,hq⟩
  · exact hn.near x y ⟨hxy,R,S,.inl ⟨hv,hc,hr.shield hv.xm hd,hs.shield hv.xn hd.symm⟩⟩
  · have hsr := Finset.disjoint_singleton_right.mp hd
    rcases h.route_far hg hc hn.toBasicReduced hX hq with hx | hy
    · exact hx.no_partner hn.toNoPartners hc hxy hv hr hsr
    · rw [Finset.pair_comm] at hc
      exact hy.no_partner hn.toNoPartners hc hxy.symm hv.exchange_leaves hr hsr
  · exact (h.route_near hp hX).no_partner hn.toNoPartners hc hxy hv.exchange_sides hs
      (Finset.disjoint_singleton_left.mp hd)
  · have he := hv.edge
    rw [Finset.singleton_union] at he
    apply (h.route_near hp hX).no_pocket hn.toNoPockets hX hc hxy (t := s)
    rw [Finset.insert_comm r x, Finset.insert_comm r y]
    exact he

theorem DoubleMark.near_side (h : DoubleMark T x G R S) : insert x (G ∪ R) ∈ edgeSplits T := by
  have he := compl_mem_edgeSplits h.far
  rw [← h.arms.union, Finset.insert_union, Finset.union_comm R G] at he
  exact he

theorem DoubleMark.far_side (h : DoubleMark T x G R S) : insert x (G ∪ S) ∈ edgeSplits T := by
  have h₁ := compl_mem_edgeSplits h.near
  have he : Rᶜ = insert x (G ∪ S) := by
    ext w
    by_cases hw : w = x
    · simp [hw,h.off]
    · have hu := h.arms.mem (z := w)
      simp only [Finset.mem_compl,Finset.mem_insert,hw,false_or] at hu ⊢
      rw [Finset.mem_union]
      have hd : w ∈ S → w ∉ R := fun hs => Finset.disjoint_right.mp h.apart hs
      tauto
  rwa [← he]

theorem DoubleMark.pair_single (h : DoubleMark T x G R S) (hg : Wing T G y z L)
    (hc : {x,y} ∈ edgeSplits T') (hn : NoRally T T') (hX : 9 < Fintype.card X)
    (hp : G.card = 2) (he : (∃ r, R = {r} ∧ EndAt T' T r) ∨
      (∃ s, S = {s} ∧ EndAt T' T s)) : False := by
  have heq : G = ({y,z} : Finset X) := by
    have hl := Finset.card_eq_zero.mp (show L.card = 0 by have := hg.size; omega)
    rw [hg.eq,hl]; rfl
  have hxy := h.xy hg
  rcases he with ⟨r,rfl,a,b,hp⟩ | ⟨s,rfl,a,b,hp⟩
  · have hside := h.near_side
    rw [heq,Finset.union_singleton,Finset.insert_comm x r] at hside
    exact (h.route_near hp hX).no_pocket hn.toNoPockets hX hc hxy hside
  · have hside := h.far_side
    rw [heq,Finset.union_singleton,Finset.insert_comm x s] at hside
    rcases h.route_far hg hc hn.toBasicReduced hX hp with hx | hy
    · exact hx.no_pocket hn.toNoPockets hX hc hxy hside
    · rw [Finset.pair_comm] at hc
      rw [Finset.insert_comm x y] at hside
      exact hy.no_pocket hn.toNoPockets hX hc hxy.symm hside

theorem terminal_shadow (hn : NoShadows T T') (hp : PairArm T T' G {x}ᶜ)
    (hr : Heavy T T' Rᶜ) (hx : x ∉ R) (hd : Disjoint R G)
    (he : insert x (G ∪ R) ∈ edgeSplits T) : False := by
  obtain ⟨d,w,a,b,hf,rfl⟩ := hp
  have hm := compl_mem_edgeSplits (singleton_mem_edgeSplits T' x)
  have hfree := hf.free hm hn.toBasicReduced hr (by simp : x ∉ ({x} : Finset X)ᶜ) hx hd
  refine PairArm.rule_cond hf hn (c := x) (R := R) (S := ∅) (fun _ _ => hr.split.1)
    (by simp [ChainCond]) (.inl ⟨hfree,rfl⟩) (by simp) ?_ (by simp) ?_ ?_
  · rw [Finset.pair_comm d w, Finset.disjoint_insert_right]
    exact ⟨hx,hd⟩
  · rwa [Finset.pair_comm d w,Finset.insert_union]
  · have hh : insert x ({x} : Finset X)ᶜ = Finset.univ := by ext u; simp
    simp [hh,ChainCond]

theorem DoubleMark.no_pair (h : DoubleMark T x G R S) (hg : Wing T G y z L)
    (hc : {x,y} ∈ edgeSplits T') (hn : NoRally T T') (hX : 9 < Fintype.card X)
    (hp : PairArm T T' G {x}ᶜ) (hcheap : Cheap T T' R ∨ Cheap T T' S) : False := by
  rcases hcheap with (hr | hr) | (hs | hs)
  · exact terminal_shadow hn.toNoShadows hp hr h.off
      (h.arms.uv.mono_left (Finset.subset_insert _ _)) h.near_side
  · exact h.pair_single hg hc hn hX hp.size.1 (.inl hr)
  · exact terminal_shadow hn.toNoShadows hp hs (h.covering hg).xn h.arms.dv h.far_side
  · exact h.pair_single hg hc hn hX hp.size.1 (.inr hs)

end WantedExt.Biology.TBRKernelWanted.Kernel
