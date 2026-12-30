/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelTwoMarks
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# One branch in each tree at a leaf

The leaf and the next two common leaves cannot face a pair: that makes the three
leaves a guard. When each branch is protected or a singleton, the neighbouring
leaf rule, the partner rule or the route rule applies.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {G H R S L M : Finset X} {x y z r s a b : X}

structure OneMark (T : UnrootedBinaryTree X) (x : X) (G R : Finset X) : Prop where
  branch : R ∈ edgeSplits T
  arms : Arms R {x} G

theorem OneMark.off (h : OneMark T x G R) : x ∉ G := Finset.disjoint_singleton_left.mp h.arms.uv

theorem OneMark.outside (h : OneMark T x G R) : x ∉ R :=
  Finset.disjoint_singleton_right.mp h.arms.du

theorem OneMark.compl (h : OneMark T x G R) : Gᶜ = insert x R := by
  rw [h.arms.join_eq, Finset.singleton_union]

theorem OneMark.end (h : OneMark T x G R) : Rᶜ = insert x G := by
  rw [← h.arms.union, Finset.singleton_union]

theorem OneMark.many (h : OneMark T x G R) (hg : Wing T G y z L) : 2 < Rᶜ.card := by
  rw [h.end, Finset.card_insert_of_notMem h.off]; have := hg.size; omega

theorem OneMark.covering (h : OneMark T x G R) (hg : Wing T G y z L) : Covering T x y R ∅ := by
  refine ⟨fun _ _ => h.branch,by simp [ChainCond],h.outside,by simp,
    Finset.disjoint_right.mp h.arms.dv hg.left,by simp,?_⟩
  rw [Finset.union_empty,Finset.insert_comm x y,← h.compl]
  exact hg.next

theorem OneMark.no_pair (h : OneMark T x G R) (h' : OneMark T' x H S)
    (hn : BasicReduced T T') (hp : PairArm T T' G H) : False := by
  obtain ⟨d,w,a,b,hf,rfl⟩ := hp
  obtain ⟨L,hb,ha,hp,hl,hl',hg,he⟩ := PairArm.reverse hf
  apply hn.guard L b a w d x
  have he' := compl_mem_edgeSplits h.branch
  rw [h.end,Finset.pair_comm w d] at he'
  refine ⟨hb,ha,hp,hl,hl',hg.ha,hg.hb,by rw [he]; exact h'.off,
    by rw [Finset.pair_comm]; exact hg.pair,he',hg.edge,hg.one,?_,?_⟩
  · apply hg.two
    · exact Finset.insert_nonempty _ _
    · rw [he]; exact ⟨x,Finset.mem_compl.mpr h'.off⟩
  · rw [he,← h'.end]; exact fun _ _ => compl_mem_edgeSplits h'.branch

theorem OneMark.both_heavy (h : OneMark T x G R) (h' : OneMark T' x H S)
    (hg : Wing T G y z L) (hh : Wing T' H y z M) (hn : Reduced T T')
    (hr : Heavy T T' Rᶜ) (hs : Heavy T' T Sᶜ) : False := by
  have hxy : x ≠ y := fun e => h.off (e.symm ▸ hg.left)
  have hshield : Shield T' T x S R := by
    obtain ⟨p,q,t,ht⟩ := hs
    exact .inr ⟨p,q,t,ht,Finset.mem_compl.mpr h'.outside,
      triple_avoids h.branch hr.split.2 h.outside ht.triple Finset.card_le_three
        (fun e => h'.outside (Heavy.inside ht e))⟩
  exact hn.near x y ⟨hxy,R,S,.inr ⟨h.covering hg,h'.covering hh,hr.shield h.outside
    (by simp),hshield⟩⟩

theorem OneMark.cherry (h : OneMark T x G {r}) (hg : G ∈ edgeSplits T) :
    {x,r} ∈ edgeSplits T := by rw [← h.compl]; exact compl_mem_edgeSplits hg

theorem OneMark.single_heavy (h : OneMark T x G {r}) (h' : OneMark T' x H S)
    (hg : Wing T G y z L) (hh : Wing T' H y z M) (hn : NoPartners T T')
    (hX : 9 < Fintype.card X) (hp : EndPair T' T r a b) (hs : Heavy T' T Sᶜ) : False := by
  have hc := h.cherry hg.side
  have hf : SingleFront T' T r x a b := ⟨hp,hp.away (by omega) (by simpa using h.outside) hc,hc⟩
  have hx : x ≠ y := fun e => h.off (e.symm ▸ hg.left)
  have hfree : FreeSide T' T r S := by
    obtain ⟨p,q,t,ht⟩ := hs
    exact ⟨p,q,t,ht,pair_misses (by omega) hc ht.triple ht.triple_size
      (fun e => h'.outside (Heavy.inside ht e))⟩
  have hv := h.covering hg
  have ha : Covering T x y ∅ {r} := by
    refine ⟨hv.n,hv.m,hv.xn,hv.xm,hv.yn,hv.ym,?_⟩
    rw [Finset.union_comm]; exact hv.edge
  exact hn.partner' r x a b y S ∅ ⟨hf.routeEnd,hx,h'.covering hh,ha,.inl ⟨hfree,rfl⟩⟩

theorem OneMark.both_single (h : OneMark T x G {r}) (h' : OneMark T' x H {s})
    (hg : Wing T G y z L) (hh : Wing T' H y z M) (hn : RouteReduced T T')
    (hX : 9 < Fintype.card X) (hp : EndPair T' T r a b) : False := by
  have hc := h.cherry hg.side
  have hf : SingleFront T' T r x a b := ⟨hp,hp.away (by omega) (by simpa using h.outside) hc,hc⟩
  have hax : a ≠ x := fun e => hf.other (by simp [e])
  have ha : a ∈ G := by
    have ht : a ∈ ({r} : Finset X)ᶜ := by simp [hp.xa.symm]
    rw [h.end, Finset.mem_insert] at ht
    exact ht.resolve_left hax
  have hr : r ∉ G := Finset.disjoint_singleton_left.mp h.arms.dv
  have hg' := h.arms.card
  rw [Finset.card_singleton, Finset.card_singleton] at hg'
  obtain ⟨haL,hbL⟩ := hg.cherry_away hh hp hr ha h.off h'.off (by simpa using h.outside)
    (.inl (by omega))
  obtain ⟨hy,hz⟩ := hg.route hr haL hbL
  have hxy : x ≠ y := fun e => h.off (e.symm ▸ hg.left)
  have hxz : x ≠ z := fun e => h.off (e.symm ▸ hg.right)
  have hxs : x ≠ s := by simpa using h'.outside
  have hs : s ∉ H := Finset.disjoint_singleton_left.mp h'.arms.dv
  have hys : y ≠ s := fun e => hs (e ▸ hh.left)
  have hzs : z ≠ s := fun e => hs (e ▸ hh.right)
  have hxM : x ∉ M := fun e => h'.off (hh.sub e)
  have hyM : y ∉ M := fun e => hh.first (Finset.mem_insert_of_mem e)
  refine hn.route' r a b {x,y,z} {s} M ⟨hp,.inl (by simp [hxy,hxz,hg.ne]),?_,
    fun _ _ => h'.branch,hh.far,by simp [hxs.symm,hys.symm,hzs.symm],
    by simp [hxM,hyM,hh.second],by simp [show s ∉ M from fun e => hs (hh.sub e)],?_⟩
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hf.route,hy,hz]
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    by_cases he : w ∈ ({s} : Finset X)
    · exact .inl he
    have h₀ := Finset.mem_compl.mpr he
    rw [h'.end,hh.eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert] at h₀
    exact .inr (((h₀.resolve_left hw.1).resolve_left hw.2.1).resolve_left hw.2.2)

theorem OneMark.no_cheap (h : OneMark T x G R) (h' : OneMark T' x H S)
    (hg : Wing T G y z L) (hh : Wing T' H y z M) (hn : NoRally T T')
    (hX : 9 < Fintype.card X) (hr : Cheap T T' R) (hs : Cheap T' T S) : False := by
  rcases hr with hr | ⟨r,rfl,a,b,hp⟩ <;> rcases hs with hs | ⟨s,rfl,c,d,hq⟩
  · exact h.both_heavy h' hg hh hn.toReduced hr hs
  · exact h'.single_heavy h hh hg hn.flip.toNoPartners hX hq hr
  · exact h.single_heavy h' hg hh hn.toNoPartners hX hp hs
  · exact h.both_single h' hg hh hn.toRouteReduced hX hp

theorem TraceEdge.mark {C : Finset X} (h : TraceEdge T T' C {x})
    (hc : (lifts T C {x}).card = 2) :
    ∃ R, OneMark T x (lowEnd T C (C \ {x})) R ∧ rate T T' R ≤ allowance T T' C {x} := by
  obtain ⟨R,hr,ha⟩ := h.two hc
  rw [lowEnd_singleton T (Finset.singleton_subset_iff.mp h.sub)] at ha
  exact ⟨R,⟨(mem_attached.mp hr).1.edge,ha⟩,allowance_ge T' hr⟩

theorem FailedEdge.split_marks {C : Finset X} {n : ℕ} (h : FailedEdge T T' C {x})
    (hn : NoRally T T') (hX : 9 < Fintype.card X) (hm : marks T T' C {x} = 2)
    (hc : (lifts T C {x}).card = 2) (hc' : (lifts T' C {x}).card = 2)
    (hr : Run T T' (lowEnd T C (C \ {x})) (lowEnd T' C (C \ {x})) (n + 2)) : False := by
  obtain ⟨R,hR,h₁⟩ := h.mark hc
  obtain ⟨S,hS,h₂⟩ := h.toTraceEdge.flip.mark hc'
  have hsize : 1 < (C \ {x}).card := by
    rw [Finset.card_sdiff_of_subset h.sub, Finset.card_singleton]
    have := h.size
    omega
  have hal := h.other.aligned
  obtain ⟨y,z,L,M,hg,hh⟩ := hr.wings hal.left hal.right
  by_cases hv : endValue T T' C (C \ {x}) < -3
  · rcases (h.other.pair hn.toBasicReduced hX hsize hv).2.2 with hp | hp
    · exact hR.no_pair hS hn.toBasicReduced hp
    · exact hS.no_pair hR hn.toBasicReduced.flip hp
  have hw := h.deficit
  have := h.leaf hn.toBasicReduced hX (Finset.card_singleton _)
  unfold edgeBudget at hw
  exact hR.no_cheap hS hg hh hn hX (rate_short (by omega) (by omega) (hR.many hg))
    (rate_short (by omega) (by omega) (hS.many hh))

end WantedExt.Biology.TBRKernelWanted.Kernel
