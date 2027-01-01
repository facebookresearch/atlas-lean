/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSplitMarks
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Finding a partner across two successive attachments

If one branch is a singleton `s` exposing a cherry on deletion, the path from `s`
to that cherry passes either the marked leaf or the first common leaf beyond the
attachments. In the other tree these two leaves form a cherry.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {G R S L M K : Finset X} {x y z s t a b : X}

theorem EndPair.avoids_cherry (hp : EndPair T' T s a b) (hn : BasicReduced T T')
    (hX : 9 < Fintype.card X) (hc : {x,y} ∈ edgeSplits T') (hxy : x ≠ y) (hx : x ≠ s)
    (hy : y ≠ s) : x ∉ ({b,a,s} : Finset X) ∧ y ∉ ({b,a,s} : Finset X) := by
  have hcard : ({b,a,s} : Finset X).card = 3 := by simp [hp.ab.symm,hp.xa.symm,hp.xb.symm]
  have haux := pair_misses (by omega) hc hp.triple hcard
  have haux' := pair_misses (by omega) (by rw [Finset.pair_comm]; exact hc : {y,x} ∈ edgeSplits T')
    hp.triple hcard
  by_cases h : x ∉ ({b,a,s} : Finset X)
  · exact ⟨h,haux h⟩
  have hx' := not_not.mp h
  have hy' : y ∈ ({b,a,s} : Finset X) := by_contra fun e => h (haux' e)
  have hi : ({x,y} : Finset X) ⊆ {a,b} := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx' hy'
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  have he := Finset.eq_of_subset_of_card_le hi (by rw [Finset.card_pair hp.ab,Finset.card_pair hxy])
  exact (hn.cherry a b hp.ab hp.pair (he ▸ hc)).elim

theorem DoubleMark.xy (h : DoubleMark T x G R S) (hg : Wing T G y z L) : x ≠ y :=
  fun e => Finset.disjoint_left.mp h.arms.uv (Finset.mem_insert_self _ _) (e.symm ▸ hg.left)

theorem DoubleMark.route_near (h : DoubleMark T x G {s} S) (hp : EndPair T' T s a b)
    (hX : 9 < Fintype.card X) : RouteEnd T' T s x a b := by
  have hf : SingleFront T' T s x a b :=
    ⟨hp,hp.away (by omega) (by simpa using h.off) h.first,h.first⟩
  exact hf.routeEnd

theorem DoubleMark.route_far (h : DoubleMark T x G R {s}) (hg : Wing T G y z L)
    (hc : {x,y} ∈ edgeSplits T') (hn : BasicReduced T T') (hX : 9 < Fintype.card X)
    (hp : EndPair T' T s a b) : RouteEnd T' T s x a b ∨ RouteEnd T' T s y a b := by
  have hs := Finset.disjoint_singleton_left.mp h.arms.du
  have hs' := Finset.disjoint_singleton_left.mp h.arms.dv
  have hx : x ≠ s := fun e => hs (by simp [e])
  have hy : y ≠ s := fun e => hs' (e ▸ hg.left)
  obtain ⟨hx',hy'⟩ := hp.avoids_cherry hn hX hc (h.xy hg) hx hy
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx' hy'
  by_cases ha : a ∈ G
  · have hb := hg.contains hp hs' ha
    have htail : ChainCond T (G.erase y) := by
      rw [hg.eq, Finset.erase_insert hg.first]; exact hg.middle
    right
    refine ⟨hp,OnRoute.of_tail htail ?_ (Finset.notMem_erase _ _) ?_
      (Finset.mem_erase.mpr ⟨Ne.symm hy'.2.1,ha⟩) (Finset.mem_erase.mpr ⟨Ne.symm hy'.1,hb⟩)⟩
    · rw [Finset.insert_erase hg.left]; exact fun _ _ => hg.side
    · rwa [Finset.insert_erase hg.left]
  · have ham : a ∈ insert x R := by
      have hi : a ∈ ({s} : Finset X)ᶜ := by simp [hp.xa.symm]
      rw [← h.arms.union,Finset.mem_union] at hi
      exact hi.resolve_right ha
    have hi := split_include (T := T) (fun _ _ => h.first) (fun _ _ => hp.pair) ham
      (by simp) (Finset.mem_insert_self _ _) (by simp [hx'.1,hx'.2.1]) hs
      (by simp [hp.xa,hp.xb])
    have hb := hi (show b ∈ ({a,b} : Finset X) by simp)
    exact .inl ⟨hp,OnRoute.of_tail (fun _ _ => h.near) (fun _ _ => h.first) h.off hs
      ((Finset.mem_insert.mp ham).resolve_left (Ne.symm hx'.2.1))
      ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hx'.1))⟩

theorem RouteEnd.no_pocket (h : RouteEnd T' T s x a b) (hn : NoPockets T T')
    (hX : 9 < Fintype.card X) (hc : {x,y} ∈ edgeSplits T') (hxy : x ≠ y)
    (hk : {s,x,y,t} ∈ edgeSplits T) : False := by
  have hy := pair_misses (by omega) hc h.pair.triple h.triple_size h.other
  have hx := h.other
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hy
  let K : Finset X := {s,x,y,t}
  have hK : K ∈ edgeSplits T := hk
  have hw : ¬ Finset.univ ⊆ K ∪ {a,b} := by
    intro hi
    have h₁ := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ,Finset.card_pair h.pair.ab] at h₁
    have hk : K.card ≤ 4 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_le_three 1)
    omega
  obtain ⟨w,-,hw⟩ := Finset.not_subset.mp hw
  rw [Finset.mem_union,not_or] at hw
  have hno : ¬ ({a,b} : Finset X) ⊆ K := by
    intro hi
    have ha := hi (show a ∈ ({a,b} : Finset X) by simp)
    have hb := hi (show b ∈ ({a,b} : Finset X) by simp)
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at ha hb
    have hat : a = t := ((ha.resolve_left h.pair.xa.symm).resolve_left
      (Ne.symm hx.2.1)).resolve_left (Ne.symm hy.2.1)
    have hbt : b = t := ((hb.resolve_left h.pair.xb.symm).resolve_left
      (Ne.symm hx.1)).resolve_left (Ne.symm hy.1)
    exact h.pair.ab (hat.trans hbt.symm)
  have hdis : Disjoint K {a,b} := by
    refine Finset.disjoint_left.mpr fun z hz hm => hno ?_
    exact split_include (T := T) (fun _ _ => hK) (fun _ _ => h.pair.pair) hz hm
      (by simp [K] : s ∈ K) (by simp [h.pair.xa,h.pair.xb]) hw.1 hw.2
  exact hn.pocket' s x a b y t ⟨h,hxy,hy.2.2,hc,hk,Finset.disjoint_right.mp hdis (by simp),
    Finset.disjoint_right.mp hdis (by simp)⟩

theorem RouteEnd.no_partner (h : RouteEnd T' T s x a b) (hn : NoPartners T T')
    (hc : {x,y} ∈ edgeSplits T') (hxy : x ≠ y) (hv : Covering T x y R {s})
    (hr : Heavy T T' Rᶜ) (hs : s ∉ R) : False := by
  have h₀ : Covering T' x y ∅ ∅ := by
    refine ⟨by simp [ChainCond],by simp [ChainCond],by simp,by simp,by simp,by simp,?_⟩
    simpa using hc
  obtain ⟨p,q,r,hg⟩ := hr
  exact hn.partner' s x a b y ∅ R ⟨h,hxy,h₀,hv,
    .inr ⟨⟨p,q,r,hg,fun e => hs (Heavy.inside hg e)⟩,rfl⟩⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
