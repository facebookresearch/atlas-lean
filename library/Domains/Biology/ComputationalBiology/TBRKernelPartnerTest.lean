/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelPartnerCap

/-!
# Testing for a partner after a singleton deletion
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

namespace Queries

variable {Γ : Context} {x d a b y : Term Γ Leaf} {s t : Term Γ Side}

theorem routeEnd (hx : Name Γ x) (hd : Name Γ d) (ha : Name Γ a) (hb : Name Γ b) :
    Test Γ (fun I e => RouteEnd I.T I.T' (x I e) (d I e) (a I e) (b I e)) := by
  refine ((endPair hx ha hb).and (onRoute hx ha hb hd)).congr fun _ _ => ?_
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.pair,h.route⟩⟩

theorem partner (hx : Name Γ x) (hd : Name Γ d) (ha : Name Γ a) (hb : Name Γ b)
    (hy : Name Γ y) (hm : Store Γ s) (hn : Store Γ t) : Test Γ (fun I e =>
      Partner I.T I.T' (x I e) (d I e) (a I e) (b I e) (y I e) (s I e) (t I e)) := by
  have h₁ := (freeSide true hx hm).and (hn.eq (empty Γ))
  have h₂ := (freeSide false hx hn).and (hm.eq (empty Γ))
  have h₃ := (covering true hd hy hm (empty Γ)).and
    ((covering false hd hy hn ((empty Γ).insert hx)).and (h₁.or h₂))
  refine ((routeEnd hx hd ha hb).and ((hd.eq hy).not.and h₃)).congr fun _ _ => ?_
  constructor
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩

theorem partnerSides (hx : Name Γ x) (hd : Name Γ d) (ha : Name Γ a) (hb : Name Γ b)
    (hy : Name Γ y) : Test Γ (fun I e => ∃ M N,
      Partner I.T I.T' (x I e) (d I e) (a I e) (b I e) (y I e) M N) := by
  suffices Test Γ (fun I e => ∃ M, ChainCond I.T M ∧ ∃ N, ChainCond I.T' N ∧
      Partner I.T I.T' (x I e) (d I e) (a I e) (b I e) (y I e) M N) by
    refine this.congr fun _ _ => ?_
    constructor
    · rintro ⟨M,-,N,-,h⟩; exact ⟨M,N,h⟩
    · rintro ⟨M,N,h⟩; exact ⟨M,h.left.m,N,h.right.m,h⟩
  apply exCluster true
  apply exCluster false
  exact partner ((hx.up _).up _) ((hd.up _).up _) ((ha.up _).up _) ((hb.up _).up _)
    ((hy.up _).up _) ((clusterHere Γ true).up _) (clusterHere _ false)

end Queries

open Queries

def partnerTest : LeafTest := fun I x => ∃ d a b y M N, Partner I.T I.T' x d a b y M N

theorem partnerTest_sound : (dropRule 1 partnerTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨_,_,_,_,_,_,h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem partnerTest_simpl : ∃ f, (dropRule 1 partnerTest).SImpl f := by
  refine test_drop 1 ?_ ?_
  · unfold partnerTest
    apply exLeaf
    apply exLeaf
    apply exLeaf
    apply exLeaf
    let Γ := Queries.bind initial taxa
    let Δ := Queries.bind Γ taxa
    exact partnerSides (((((here initial).up taxa).up taxa).up taxa).up taxa)
      ((((here Γ).up taxa).up taxa).up taxa) (((here Δ).up taxa).up taxa)
      ((here (Queries.bind Δ taxa)).up taxa) (here _)
  · rintro I x ⟨d,a,b,y,M,N,h⟩
    have := Finset.card_le_univ ({x,a,b} : Finset (Fin I.m))
    rw [Finset.card_insert_of_notMem (by simp [h.front.pair.xa,h.front.pair.xb]),
      Finset.card_pair h.front.pair.ab, Fintype.card_fin] at this
    omega

def partnerRule : Rule := (dropRule 1 partnerTest).union (dropRule 1 partnerTest).exchange

theorem partnerRule_both : partnerRule.Sound ∧ ∃ f, partnerRule.SImpl f := by
  obtain ⟨f,hf⟩ := partnerTest_simpl
  exact ⟨partnerTest_sound.union partnerTest_sound.exchange, _, hf.union hf.exchange⟩

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}

structure NoPartners (T T' : UnrootedBinaryTree X) : Prop extends NoShadows T T' where
  partner : ∀ x d a b y M N, ¬ Partner T T' x d a b y M N
  partner' : ∀ x d a b y M N, ¬ Partner T' T x d a b y M N

theorem NoPartners.flip (h : NoPartners T T') : NoPartners T' T :=
  ⟨h.toNoShadows.flip,h.partner',h.partner⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
