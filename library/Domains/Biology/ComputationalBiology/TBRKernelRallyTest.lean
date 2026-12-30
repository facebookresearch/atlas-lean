/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRally

/-!
# Searching for a regrouping along a route

The two exterior sides and the leaf to delete determine the set to be regrouped.
We search both orders of the two trees for those sides.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {K L R : Finset X} {x d a b v : X}

theorem Rally.inside_eq (h : Rally T T' x d a b v K L R) : K = (insert x (L ∪ R))ᶜ := by
  ext z
  rw [Finset.mem_compl,Finset.mem_insert,Finset.mem_union,not_or,not_or]
  exact ⟨fun hz => ⟨fun e => h.outside (e ▸ hz),Finset.disjoint_right.mp h.lk hz,
    Finset.disjoint_right.mp h.rk hz⟩, fun ⟨hz,h₁,h₂⟩ => by_contra fun he =>
      (h.cover z hz he).elim h₁ h₂⟩

namespace Queries

variable {Γ : Context} {u y p q w : Term Γ Leaf} {s t k : Term Γ Side}

theorem rallyCut (hx : Name Γ u) (ha : Name Γ p) (hb : Name Γ q)
    (hl : Store Γ s) (hr : Store Γ t) : Test Γ (fun I e => ∃ S ∈ edgeSplits I.T',
      u I e ∈ S ∧ p I e ∉ S ∧ q I e ∉ S ∧ s I e ⊆ S ∧ t I e ⊆ Sᶜ) := by
  apply exEdge false
  have hS := edgeHere Γ false
  have hi := ((hl.up (edges false)).sub hS).and ((hr.up (edges false)).sub hS.compl)
  exact ((hx.up _).mem hS).and (((ha.up _).mem hS).not.and (((hb.up _).mem hS).not.and hi))

theorem rallySpare (hd : Name Γ y) (hv : Name Γ w) (hk : Store Γ k) :
    Test Γ (fun I e => ∃ z ∈ k I e, z ≠ y I e ∧ z ≠ w I e) := by
  apply exLeaf
  have hz := here Γ
  exact (hz.mem (hk.up taxa)).and ((hz.eq (hd.up taxa)).not.and (hz.eq (hv.up taxa)).not)

theorem rally (hx : Name Γ u) (hd : Name Γ y) (ha : Name Γ p) (hb : Name Γ q)
    (hv : Name Γ w) (hl : Store Γ s) (hr : Store Γ t) : Test Γ (fun I e =>
      Rally I.T I.T' (u I e) (y I e) (p I e) (q I e) (w I e)
        (insert (u I e) (s I e ∪ t I e))ᶜ (s I e) (t I e)) := by
  have hk := ((hl.union hr).insert hx).compl
  have hz := hk.insert hx
  have h₁ := (hl.cond false).and ((hr.cond false).and ((hk.edge true).and
    (rallyCut hx ha hb hl hr)))
  have h₂ := (hl.cond true).and ((hr.cond true).and ((hz.edge false).and
    ((ha.mem hz).not.and ((hb.mem hz).not.and (rallySpare hd hv hk)))))
  have h₃ := (testAgreement hk).and (((hl.inter hr).eq (empty Γ)).and (h₁.or h₂))
  have h₄ := (onRoute hx ha hb hv).and (((hd.mem hk).and (hv.mem hk)).and h₃)
  refine ((routeEnd hx hd ha hb).and ((hd.eq hv).not.and h₄)).congr fun I e => ?_
  constructor
  · rintro ⟨hf,hn,ho,hi,hg,he,ht⟩
    refine ⟨hf,hn,ho,hi,by simp,hg,?_,?_,Finset.disjoint_iff_inter_eq_empty.mpr he,?_,ht⟩
    · exact Finset.disjoint_left.mpr fun _ hm hc => Finset.mem_compl.mp hc
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
    · exact Finset.disjoint_left.mpr fun _ hm hc => Finset.mem_compl.mp hc
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
    · intro z hz' hm
      rw [Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_union] at hm
      exact hm.resolve_left hz'
  · intro h
    exact ⟨h.front,h.ne,h.route,h.inside,h.agree,Finset.disjoint_iff_inter_eq_empty.mp h.lr,h.ends⟩

theorem rallySidesFor (i : Bool) (hx : Name Γ u) (hd : Name Γ y) (ha : Name Γ p) (hb : Name Γ q)
    (hv : Name Γ w) : Test Γ (fun I e => ∃ L, ChainCond (tree i I) L ∧
      ∃ R, ChainCond (tree i I) R ∧ Rally I.T I.T' (u I e) (y I e) (p I e) (q I e) (w I e)
        (insert (u I e) (L ∪ R))ᶜ L R) := by
  apply exCluster i
  apply exCluster i
  exact rally ((hx.up _).up _) ((hd.up _).up _) ((ha.up _).up _) ((hb.up _).up _) ((hv.up _).up _)
    ((clusterHere Γ i).up _) (clusterHere _ i)

theorem rallySides (hx : Name Γ u) (hd : Name Γ y) (ha : Name Γ p) (hb : Name Γ q)
    (hv : Name Γ w) : Test Γ (fun I e => ∃ K L R,
      Rally I.T I.T' (u I e) (y I e) (p I e) (q I e) (w I e) K L R) := by
  refine ((rallySidesFor true hx hd ha hb hv).or
    (rallySidesFor false hx hd ha hb hv)).congr fun _ _ => ?_
  constructor
  · rintro (⟨L,-,R,-,h⟩ | ⟨L,-,R,-,h⟩) <;> exact ⟨_,L,R,h⟩
  · rintro ⟨K,L,R,h⟩
    have he := h.inside_eq
    subst K
    rcases h.ends with ⟨hl,hr,-⟩ | ⟨hl,hr,-⟩
    · exact .inr ⟨L,hl,R,hr,h⟩
    · exact .inl ⟨L,hl,R,hr,h⟩

end Queries

open Queries

def rallyTest : LeafTest := fun I x => ∃ d a b v K L R, Rally I.T I.T' x d a b v K L R

theorem rallyTest_sound : (dropRule 1 rallyTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨_,_,_,_,_,_,_,h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem rallyTest_simpl : ∃ f, (dropRule 1 rallyTest).SImpl f := by
  refine test_drop 1 ?_ ?_
  · unfold rallyTest
    apply exLeaf
    apply exLeaf
    apply exLeaf
    apply exLeaf
    let Γ := Queries.bind initial taxa
    let Δ := Queries.bind Γ taxa
    exact rallySides (((((here initial).up taxa).up taxa).up taxa).up taxa)
      ((((here Γ).up taxa).up taxa).up taxa) (((here Δ).up taxa).up taxa)
      ((here (Queries.bind Δ taxa)).up taxa) (here _)
  · rintro I x ⟨d,a,b,v,K,L,R,h⟩
    have := Finset.card_le_univ ({b,a,x} : Finset (Fin I.m))
    rw [h.front.triple_size,Fintype.card_fin] at this
    omega

def rallyRule : Rule := (dropRule 1 rallyTest).union (dropRule 1 rallyTest).exchange

theorem rallyRule_both : rallyRule.Sound ∧ ∃ f, rallyRule.SImpl f := by
  obtain ⟨f,hf⟩ := rallyTest_simpl
  exact ⟨rallyTest_sound.union rallyTest_sound.exchange, _, hf.union hf.exchange⟩

structure NoRally (T T' : UnrootedBinaryTree X) : Prop extends NoPockets T T' where
  rally : ∀ x d a b v K L R, ¬ Rally T T' x d a b v K L R
  rally' : ∀ x d a b v K L R, ¬ Rally T' T x d a b v K L R

theorem NoRally.flip (h : NoRally T T') : NoRally T' T :=
  ⟨h.toNoPockets.flip,h.rally',h.rally⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
