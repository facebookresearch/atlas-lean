/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelNeighbours

/-!
# A polynomial test for short arms behind two barriers
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

namespace Queries

variable {Γ : Context} {s t : Term Γ Side} {x y a b c : Term Γ Leaf}

theorem barrier (u : Bool) (hs : Store Γ s) (ha : Name Γ a) (hb : Name Γ b) (hc : Name Γ c) :
    Test Γ (fun I v => Barrier (tree (!u) I) (tree u I) (s I v) (a I v) (b I v) (c I v)) := by
  have h₁ := hs.insert ha
  have h₂ := h₁.insert hb
  have h₃ := h₂.insert hc
  have ht := (pair hb ha).insert hc
  have hsplit := (hs.edge u).and ((h₁.edge u).and ((h₂.edge u).and (h₃.cond u)))
  have htop := ((pair hb ha).edge (!u)).and ((ht.edge (!u)).and hsplit)
  have htest := (ha.mem hs).not.and ((hb.mem h₁).not.and ((hc.mem h₂).not.and htop))
  refine htest.congr fun I v => ?_
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩; exact ⟨a, b, c, d, e, f, g, h, i⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩; exact ⟨a, b, c, d, e, f, g, h, i⟩

theorem across (hs : Store Γ s) (ht : Store Γ t) : Test Γ (fun I v => Across (s I v) (t I v)) :=
  ((((ht.inter hs).eq (empty Γ)).not).and (ht.sub hs).not).congr fun _ _ => by
    rw [Across, Finset.nonempty_iff_ne_empty]

theorem covering (u : Bool) (hx : Name Γ x) (hy : Name Γ y) (hs : Store Γ s) (ht : Store Γ t) :
    Test Γ (fun I v => Covering (tree u I) (x I v) (y I v) (s I v) (t I v)) := by
  have h₁ := (hy.mem hs).not.and ((hy.mem ht).not.and
    ((((hs.union ht).insert hy).insert hx).edge u))
  have h₂ := (hx.mem hs).not.and ((hx.mem ht).not.and h₁)
  refine ((hs.cond u).and ((ht.cond u).and h₂)).congr fun _ _ => ?_
  constructor
  · rintro ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩
  · rintro ⟨a, b, c, d, e, f, g⟩; exact ⟨a, b, c, d, e, f, g⟩

theorem shield (u : Bool) (hx : Name Γ x) (hs : Store Γ s) (ht : Store Γ t) :
    Test Γ (fun I v => Shield (tree u I) (tree (!u) I) (x I v) (s I v) (t I v)) := by
  unfold Shield
  refine (hs.eq (empty Γ)).or ?_
  apply exLeaf
  apply exLeaf
  apply exLeaf
  have ha := ((here Γ).up taxa).up taxa
  have hb := (here (bind Γ taxa)).up taxa
  have hc := here (bind (bind Γ taxa) taxa)
  have hm := (((hs.up taxa).up taxa).up taxa).compl
  have hn := ((ht.up taxa).up taxa).up taxa
  have h₁ := ((hx.up taxa).up taxa).up taxa
  exact (barrier u hm ha hb hc).and ((h₁.mem hm).and (across hn ((pair hb ha).insert hc)).not)

theorem neighbour_same (hx : Name Γ x) (hy : Name Γ y) :
    Test Γ (fun I v => ∃ M N, Covering I.T (x I v) (y I v) M N ∧ {x I v, y I v} ∈ edgeSplits I.T' ∧
      Shield I.T I.T' (x I v) M N ∧ Shield I.T I.T' (x I v) N M) := by
  suffices Test Γ (fun I v => ∃ M, ChainCond I.T M ∧ ∃ N, ChainCond I.T N ∧
      Covering I.T (x I v) (y I v) M N ∧ {x I v, y I v} ∈ edgeSplits I.T' ∧
      Shield I.T I.T' (x I v) M N ∧ Shield I.T I.T' (x I v) N M) by
    refine this.congr fun _ _ => ?_
    constructor
    · rintro ⟨M, -, N, -, h⟩; exact ⟨M, N, h⟩
    · rintro ⟨M, N, h⟩; exact ⟨M, h.1.m, N, h.1.n, h⟩
  apply exCluster true
  apply exCluster true
  have h₁ := (hx.up (clusters true)).up (clusters true)
  have h₂ := (hy.up (clusters true)).up (clusters true)
  have hm := (clusterHere Γ true).up (clusters true)
  have hn := clusterHere (bind Γ (clusters true)) true
  exact (covering true h₁ h₂ hm hn).and (((pair h₁ h₂).edge false).and
    ((shield true h₁ hm hn).and (shield true h₁ hn hm)))

theorem neighbour_opposite (hx : Name Γ x) (hy : Name Γ y) :
    Test Γ (fun I v => ∃ M N, Covering I.T (x I v) (y I v) M ∅ ∧
      Covering I.T' (x I v) (y I v) N ∅ ∧ Shield I.T I.T' (x I v) M ∅ ∧
      Shield I.T' I.T (x I v) N M) := by
  suffices Test Γ (fun I v => ∃ M, ChainCond I.T M ∧ ∃ N, ChainCond I.T' N ∧
      Covering I.T (x I v) (y I v) M ∅ ∧ Covering I.T' (x I v) (y I v) N ∅ ∧
      Shield I.T I.T' (x I v) M ∅ ∧ Shield I.T' I.T (x I v) N M) by
    refine this.congr fun _ _ => ?_
    constructor
    · rintro ⟨M, -, N, -, h⟩; exact ⟨M, N, h⟩
    · rintro ⟨M, N, h⟩; exact ⟨M, h.1.m, N, h.2.1.m, h⟩
  apply exCluster true
  apply exCluster false
  have h₁ := (hx.up (clusters true)).up (clusters false)
  have h₂ := (hy.up (clusters true)).up (clusters false)
  have hm := (clusterHere Γ true).up (clusters false)
  have hn := clusterHere (bind Γ (clusters true)) false
  exact (covering true h₁ h₂ hm (empty _)).and ((covering false h₁ h₂ hn (empty _)).and
    ((shield true h₁ hm (empty _)).and (shield false h₁ hn hm)))

theorem neighbours (hx : Name Γ x) (hy : Name Γ y) :
    Test Γ (fun I v => Neighbours I.T I.T' (x I v) (y I v)) := by
  refine ((hx.eq hy).not.and ((neighbour_same hx hy).or (neighbour_opposite hx hy))).congr
    fun _ _ => ?_
  constructor
  · rintro ⟨hne, ⟨M, N, h⟩ | ⟨M, N, h⟩⟩
    · exact ⟨hne, M, N, Or.inl h⟩
    · exact ⟨hne, M, N, Or.inr h⟩
  · rintro ⟨hne, M, N, h | h⟩
    · exact ⟨hne, Or.inl ⟨M, N, h⟩⟩
    · exact ⟨hne, Or.inr ⟨M, N, h⟩⟩

end Queries

open Queries

def neighbourTest : LeafTest := fun I x => ∃ y, Neighbours I.T I.T' x y

theorem neighbourTest_sound : (dropRule 0 neighbourTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨y, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem neighbourTest_simpl : ∃ f, (dropRule 0 neighbourTest).SImpl f := by
  refine test_drop 0 ?_ ?_
  · unfold neighbourTest
    apply exLeaf
    exact neighbours ((here initial).up taxa) (here _)
  · rintro I x ⟨y, h⟩
    obtain ⟨M, N, h₁ | h₁⟩ := h.sides
    all_goals
      obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits h₁.1.edge
      have hne : z ∉ ({x, y} : Finset (Fin I.m)) := fun he => Finset.mem_compl.mp hz
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp)
      have := Finset.card_le_univ (insert z ({x, y} : Finset (Fin I.m)))
      rw [Finset.card_insert_of_notMem hne, Finset.card_pair h.ne, Fintype.card_fin] at this
      omega

def neighbourRule : Rule := (dropRule 0 neighbourTest).union (dropRule 0 neighbourTest).exchange

theorem neighbourRule_both : neighbourRule.Sound ∧ ∃ f, neighbourRule.SImpl f := by
  obtain ⟨f, hf⟩ := neighbourTest_simpl
  exact ⟨neighbourTest_sound.union neighbourTest_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
