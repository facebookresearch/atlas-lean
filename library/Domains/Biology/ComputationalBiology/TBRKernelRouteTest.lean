/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRoute

/-!
# Detecting a triple on the route to a cherry

The two exterior sides determine the set of leaves to regroup, so it suffices to search
over pairs of splits, allowing empty sides. A third split certifies each path membership.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x a b : X} {K L R : Finset X}

theorem RouteTriple.inside (h : RouteTriple T T' x a b K L R) : K = (L ∪ R)ᶜ := by
  ext z
  rw [Finset.mem_compl, Finset.mem_union, not_or]
  exact ⟨fun hz => ⟨Finset.disjoint_right.mp h.lk hz, Finset.disjoint_right.mp h.rk hz⟩,
    fun ⟨hl, hr⟩ => by_contra fun hn => (h.cover z hn).elim hl hr⟩

namespace Queries

variable {Γ : Context} {s t : Term Γ Side} {u v w z : Term Γ Leaf}

theorem Store.three (hs : Store Γ s) : Test Γ (fun I e => (s I e).card = 3) := by
  suffices Test Γ (fun I e => ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s I e = {x, y, z}) from
    this.congr fun _ _ => Finset.card_eq_three.symm
  apply exLeaf
  apply exLeaf
  apply exLeaf
  have hx := ((here Γ).up taxa).up taxa
  have hy := (here (bind Γ taxa)).up taxa
  have hz := here (bind (bind Γ taxa) taxa)
  have he := (((hs.up taxa).up taxa).up taxa).eq ((pair hy hz).insert hx)
  exact (hx.eq hy).not.and ((hx.eq hz).not.and ((hy.eq hz).not.and he))

theorem endPair (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w) :
    Test Γ (fun I e => EndPair I.T I.T' (u I e) (v I e) (w I e)) := by
  have hh := ((pair hv hu).edge true).and ((((pair hv hu).insert hw).edge true).and
    ((pair hv hw).edge false))
  refine ((hu.eq hv).not.and ((hu.eq hw).not.and ((hv.eq hw).not.and hh))).congr fun _ _ => ?_
  constructor
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, e, f⟩
  · rintro ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, e, f⟩

theorem onRoute (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w) (hz : Name Γ z) :
    Test Γ (fun I e => OnRoute I.T' (u I e) (v I e) (w I e) (z I e)) := by
  unfold OnRoute
  apply exEdge false
  have hs := edgeHere Γ false
  have h₁ := hz.up (edges false)
  have h₂ := hs.insert h₁
  have h₃ := ((hv.up (edges false)).mem h₂).not.and ((hw.up (edges false)).mem h₂).not
  exact (h₂.edge false).and ((h₁.mem hs).not.and (((hu.up (edges false)).mem hs).and h₃))

theorem routeTriple (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w) (hs : Store Γ s)
    (ht : Store Γ t) : Test Γ (fun I e => RouteTriple I.T I.T' (u I e) (v I e) (w I e)
      (s I e ∪ t I e)ᶜ (s I e) (t I e)) := by
  have hk := (hs.union ht).compl
  have hr := onRoute (hu.up taxa) (hv.up taxa) (hw.up taxa) (here Γ)
  have hp := allLeaf (P := fun I e z => z ∈ (s I e ∪ t I e)ᶜ →
    OnRoute I.T' (u I e) (v I e) (w I e) z) (((here Γ).mem (hk.up taxa)).imp hr)
  have hdis := (hs.inter ht).eq (empty Γ)
  have h₁ := (hs.cond true).and ((ht.cond true).and hdis)
  have htwo : Test Γ (fun I e => (s I e ∪ t I e)ᶜ.card = 2) := by
    suffices Test Γ (fun I e => ∃ x y, x ≠ y ∧ (s I e ∪ t I e)ᶜ = {x, y}) from
      this.congr fun _ _ => Finset.card_eq_two.symm
    apply exLeaf
    apply exLeaf
    have hx := (here Γ).up taxa
    have hy := here (bind Γ taxa)
    exact (hx.eq hy).not.and (((hk.up taxa).up taxa).eq (pair hx hy))
  have hsize := hk.three.or (htwo.and (ht.eq (empty Γ)))
  refine ((endPair hu hv hw).and (hsize.and (hp.and h₁))).congr fun I e => ?_
  constructor
  · rintro ⟨he, hc, hq, hL, hR, hd⟩
    refine ⟨he, hc, hq, hL, hR, ?_, ?_, Finset.disjoint_iff_inter_eq_empty.mpr hd, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ hz h =>
        Finset.mem_compl.mp h (Finset.mem_union_left _ hz)
    · exact Finset.disjoint_left.mpr fun _ hz h =>
        Finset.mem_compl.mp h (Finset.mem_union_right _ hz)
    · intro z hz
      exact Finset.mem_union.mp (by_contra fun h => hz (Finset.mem_compl.mpr h))
  · intro h
    exact ⟨h.pair, h.size, h.path, h.left, h.right, Finset.disjoint_iff_inter_eq_empty.mp h.lr⟩

theorem routeSides (hu : Name Γ u) (hv : Name Γ v) (hw : Name Γ w) :
    Test Γ (fun I e => ∃ K L R, RouteTriple I.T I.T' (u I e) (v I e) (w I e) K L R) := by
  suffices Test Γ (fun I e => ∃ L, ChainCond I.T L ∧ ∃ R, ChainCond I.T R ∧
      RouteTriple I.T I.T' (u I e) (v I e) (w I e) (L ∪ R)ᶜ L R) by
    refine this.congr fun _ _ => ?_
    constructor
    · rintro ⟨L, -, R, -, h⟩
      exact ⟨_, L, R, h⟩
    · rintro ⟨K, L, R, h⟩
      exact ⟨L, h.left, R, h.right, h.inside ▸ h⟩
  apply exCluster true
  apply exCluster true
  exact routeTriple ((hu.up (clusters true)).up (clusters true))
    ((hv.up (clusters true)).up (clusters true)) ((hw.up (clusters true)).up (clusters true))
    ((clusterHere Γ true).up (clusters true)) (clusterHere _ true)

end Queries

open Queries

def routeTest : LeafTest := fun I x => ∃ a b K L R, RouteTriple I.T I.T' x a b K L R

theorem routeTest_sound : (dropRule 1 routeTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨a, b, K, L, R, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem routeTest_simpl : ∃ f, (dropRule 1 routeTest).SImpl f := by
  refine test_drop 1 ?_ ?_
  · unfold routeTest
    apply exLeaf
    apply exLeaf
    exact routeSides (((here initial).up taxa).up taxa) ((here (bind initial taxa)).up taxa)
      (here _)
  · rintro I x ⟨a, b, K, L, R, h⟩
    have hx : x ∉ K := fun hh => (h.path _ hh).avoids (by simp)
    have := Finset.card_le_univ (insert x K)
    rw [Finset.card_insert_of_notMem hx, Fintype.card_fin] at this
    have := h.size
    omega

def routeRule : Rule := (dropRule 1 routeTest).union (dropRule 1 routeTest).exchange

theorem routeRule_both : routeRule.Sound ∧ ∃ f, routeRule.SImpl f := by
  obtain ⟨f, hf⟩ := routeTest_simpl
  exact ⟨routeTest_sound.union routeTest_sound.exchange, _, hf.union hf.exchange⟩

structure RouteReduced (T T' : UnrootedBinaryTree X) : Prop extends Reduced T T' where
  route : ∀ x a b K L R, ¬ RouteTriple T T' x a b K L R
  route' : ∀ x a b K L R, ¬ RouteTriple T' T x a b K L R

theorem RouteReduced.flip (h : RouteReduced T T') : RouteReduced T' T :=
  ⟨h.toReduced.flip, h.route', h.route⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
