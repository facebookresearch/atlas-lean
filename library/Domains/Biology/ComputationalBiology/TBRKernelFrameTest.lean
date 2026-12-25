/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSwitch
public import Domains.Biology.ComputationalBiology.TBRKernelQueries

/-!
# Polynomial testing of frame conditions

A labelling by finitely many tags is tested through the preimage of each tag. A row or a
column of a frame is displayed if a listed side, or one of the two trivial sets, agrees
with it away from the taxon to be deleted.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Queries

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Fork

variable {Γ : Context} {s t : Term Γ Side} {x y a b c d : Term Γ Leaf}

theorem Test.any {ι : Type} [Finite ι] {P : ι → Formula Γ} (h : ∀ i, Test Γ (P i)) :
    Test Γ (fun I v => ∃ i, P i I v) :=
  (Test.finite (P := fun i I v => ¬ P i I v) (fun i => (h i).not)).not.congr fun _ _ => by simp

theorem pair (ha : Name Γ a) (hb : Name Γ b) : Store Γ (fun I v => {a I v, b I v}) :=
  ((empty Γ).insert hb).insert ha

theorem testSeparates (u : Bool) (hs : Store Γ s) (ht : Store Γ t) :
    Test Γ (fun I v => Separates (tree u I) (s I v) (t I v)) :=
  exEdge u (P := fun I v A => s I v ⊆ A ∧ t I v ⊆ Aᶜ)
    (((hs.up _).sub (edgeHere Γ u)).and ((ht.up _).sub (edgeHere Γ u).compl))

theorem testQuartet (u : Bool) (ha : Name Γ a) (hb : Name Γ b) (hc : Name Γ c) (hd : Name Γ d) :
    Test Γ (fun I v => DisplaysQuartet (tree u I) (a I v) (b I v) (c I v) (d I v)) :=
  (testSeparates u (pair ha hb) (pair hc hd)).congr fun _ _ =>
    (displaysQuartet_iff_separates _ _ _ _ _).symm

theorem testNodup (ha : Name Γ a) (hb : Name Γ b) (hc : Name Γ c) (hd : Name Γ d) :
    Test Γ (fun I v => [a I v, b I v, c I v, d I v].Nodup) := by
  have h₁ := ((ha.eq hb).or ((ha.eq hc).or (ha.eq hd))).not
  have h₂ := ((hb.eq hc).or (hb.eq hd)).not
  exact (h₁.and (h₂.and (hc.eq hd).not)).congr fun _ _ => by simp

theorem testAgreement (hs : Store Γ s) : Test Γ (fun I v => PairsAgree I.T I.T' (s I v)) := by
  suffices Test Γ (fun I v => QuartetsAgree I.T I.T' (s I v)) from
    this.congr (fun _ _ => quartetsAgree_iff_pairsAgree)
  unfold QuartetsAgree
  apply allLeaf
  have ha := here Γ
  have hs₁ := hs.up taxa
  refine (ha.mem hs₁).imp ?_
  apply allLeaf
  have hb := here (bind Γ taxa)
  have hs₂ := hs₁.up taxa
  refine (hb.mem hs₂).imp ?_
  apply allLeaf
  have hc := here (bind (bind Γ taxa) taxa)
  have hs₃ := hs₂.up taxa
  refine (hc.mem hs₃).imp ?_
  apply allLeaf
  have hd := here (bind (bind (bind Γ taxa) taxa) taxa)
  have h₁ := ((ha.up taxa).up taxa).up taxa
  have h₂ := (hb.up taxa).up taxa
  have h₃ := hc.up taxa
  exact (hd.mem (hs₃.up taxa)).imp ((testNodup h₁ h₂ h₃ hd).imp
    ((testQuartet true h₁ h₂ h₃ hd).iff (testQuartet false h₁ h₂ h₃ hd)))

theorem testChain (u : Bool) (hs : Store Γ s) (ha : Name Γ a) (hb : Name Γ b)
    (hc : Name Γ c) (hd : Name Γ d) :
    Test Γ (fun I v => IsChain (tree u I) (s I v) [a I v, b I v, c I v, d I v]) := by
  have t₁ := hs.insert ha
  have t₂ := t₁.insert hb
  have t₃ := t₂.insert hc
  have t₄ := t₃.insert hd
  have t₀ := (hs.cond u).and ((t₁.cond u).and ((t₂.cond u).and ((t₃.cond u).and (t₄.cond u))))
  exact ((testNodup ha hb hc hd).and ((ha.mem hs).not.and ((hb.mem hs).not.and
    ((hc.mem hs).not.and ((hd.mem hs).not.and t₀))))).congr fun _ _ =>
      (isChain_four_iff _ _ _ _ _ _).symm

abbrev Labels (I : AbsInst) := Leaf I → Tag

def Tagged (Γ : Context) (f : Term Γ Labels) : Prop :=
  ∀ i : Tag, Store Γ (fun I v => Finset.univ.filter fun z => f I v z = i)

variable {f : Term Γ Labels}

theorem Tagged.up (h : Tagged Γ f) {A : AbsInst → Type} {R : Type}
    [MetaMathlibExt.BitstringEncoding R] (d : Domain A R) :
    Tagged (bind Γ d) (fun I v => f I v.1) := fun i => (h i).up d

theorem Tagged.isTag (h : Tagged Γ f) (hx : Name Γ x) (i : Tag) :
    Test Γ (fun I v => f I v (x I v) = i) := (hx.mem (h i)).congr fun _ _ => by simp

theorem Tagged.isIn (h : Tagged Γ f) (hx : Name Γ x) (r : Region) :
    Test Γ (fun I v => r (f I v (x I v)) = true) := by
  have h' := Test.any (P := fun i I v => f I v (x I v) = i ∧ r i = true)
    (fun i => (h.isTag hx i).and (Test.const Γ _))
  exact h'.congr fun _ _ => by simp

theorem Tagged.same (h : Tagged Γ f) (hx : Name Γ x) (hy : Name Γ y) :
    Test Γ (fun I v => f I v (x I v) = f I v (y I v)) := by
  have h' := Test.any (P := fun i I v => f I v (x I v) = i ∧ f I v (y I v) = i)
    (fun i => (h.isTag hx i).and (h.isTag hy i))
  exact h'.congr fun _ _ => by simp [eq_comm]

theorem Tagged.display (h : Tagged Γ f) (hx : Name Γ x) (u : Bool) (r : Region) :
    Test Γ (fun I v => Displays (tree u I) (x I v) (f I v) r) := by
  unfold Displays
  apply exCluster u
  apply allLeaf
  have hz := here (bind Γ (clusters u))
  exact (hz.eq ((hx.up (clusters u)).up taxa)).not.imp
    ((hz.mem ((clusterHere Γ u).up taxa)).iff (((h.up (clusters u)).up taxa).isIn hz r))

theorem Tagged.core (h : Tagged Γ f) (hx : Name Γ x) :
    Store Γ (fun I v => coreSet (x I v) (f I v)) := by
  apply Store.ofMem
  exact (((here Γ).eq (hx.up taxa)).not.and ((h.up taxa).isIn (here Γ) inside)).congr
    fun _ _ => mem_coreSet.symm

theorem Tagged.frame (h : Tagged Γ f) (hx : Name Γ x) :
    Test Γ (fun I v => Frame I.T I.T' (x I v) (f I v)) := by
  have h₁ := Test.finite (P := fun i I v => Displays I.T (x I v) (f I v) (row i))
    (fun i => h.display hx true (row i))
  have h₂ := Test.finite (P := fun i I v => Displays I.T' (x I v) (f I v) (col i))
    (fun i => h.display hx false (col i))
  have h₃ : Test Γ (fun I v => ∀ i, inside i = true → ∃ z, z ≠ x I v ∧ f I v z = i) := by
    apply Test.finite (P := fun i I v => inside i = true → ∃ z, z ≠ x I v ∧ f I v z = i)
    intro i
    refine (Test.const _ _).imp ?_
    apply exLeaf
    exact ((here Γ).eq (hx.up taxa)).not.and ((h.up taxa).isTag (here Γ) i)
  have h₄ : Test Γ (fun I v => ∀ z w, z ≠ x I v → w ≠ x I v → inside (f I v z) = true →
      f I v z = f I v w → z = w) := by
    apply allLeaf
    apply allLeaf
    have hz := (here Γ).up taxa
    have hw := here (bind Γ taxa)
    have hh := (h.up taxa).up taxa
    have hhx := (hx.up taxa).up taxa
    exact (hz.eq hhx).not.imp ((hw.eq hhx).not.imp ((hh.isIn hz inside).imp
      ((hh.same hz hw).imp (hz.eq hw))))
  exact (h₁.and (h₂.and (h₃.and (h₄.and (testAgreement (h.core hx)))))).congr fun _ _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.left, h.right, h.core, h.unique, h.agree⟩⟩

end WantedExt.Biology.TBRKernelWanted.Kernel.Queries
