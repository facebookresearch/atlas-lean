/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelFront

/-!
# A double break with a shared four-leaf side

If the singleton partner of an end pair is the fourth leaf of a common side, removing
the singleton saves a part. Either its part exits the pendant triple, or the fourth leaf
is separated from that part and the two parts fit inside the common side.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {e : Y ↪ X}
  {d x a b : X}

structure LoopEnd (T T' : UnrootedBinaryTree X) (x d a b : X) : Prop where
  pair : EndPair T T' x a b
  other : d ∉ ({b, a, x} : Finset X)
  side : {x, d, a, b} ∈ edgeSplits T
  side' : {x, d, a, b} ∈ edgeSplits T'
  cherry : {d, x} ∈ edgeSplits T'

theorem LoopEnd.maf_eq (h : LoopEnd T T' x d a b) (hd : DeletesTo T x e U)
    (hd' : DeletesTo T' x e U') : mafNumber T T' = mafNumber U U' + 1 := by
  refine le_antisymm (mafNumber_le_succ_of_deletesTo hd hd') ?_
  obtain ⟨F, hf, hc⟩ := optimal T T'
  obtain ⟨A, hA, hx⟩ := F.exists_mem (Finset.mem_univ x)
  suffices mafNumber U U' + 2 ≤ F.parts.card by omega
  have hn := h.other
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  by_cases hs : A ⊆ {b, a, x}
  · by_cases hsg : A ⊆ {x}
    · exact mafNumber_decrease_of_parts hd hd' hf (C := ∅)
        (pairsAgree_of_card_le_three (by simp)) (by simp)
        (by simpa using (show 1 ≤ (F.parts.filter (· ⊆ ({x} : Finset X))).card from
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hsg⟩⟩))
    obtain ⟨y, hy, hyx⟩ := Finset.not_subset.mp hsg
    have hdA : d ∉ A := fun he => h.other (hs he)
    have hy' : y ∉ ({d, x} : Finset X) := fun he => hyx ((Finset.mem_insert.mp he).resolve_left
      (fun e => hdA (e ▸ hy)))
    obtain ⟨B, hB, hdb⟩ := F.exists_mem (Finset.mem_univ d)
    have hne : B ≠ A := fun he => hdA (he ▸ hdb)
    have hsb := between_part ((isAgreementForest_iff.mp hf).2 B hB A hA hne).2
      (P₀ := {x}) (Q₀ := {d, x}) (fun _ _ => singleton_mem_edgeSplits T' x)
      (fun _ _ => h.cherry) (Finset.subset_insert _ _)
      (fun _ he hn => (Finset.mem_insert.mp he).resolve_right hn)
      (by simp [hn.2.2]) (by simp) hdb hx (by simp) hy hy'
    refine mafNumber_decrease_of_parts hd hd' hf (C := {d, a, b})
      (pairsAgree_of_card_le_three Finset.card_le_three) ?_ ?_
    · intro D _ hdis _
      have hh : D ⊆ ({x, d, a, b} : Finset X)ᶜ := fun _ hz =>
        Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hz)
      exact ⟨⟨_, h.side, Finset.subset_insert _ _, hh⟩, ⟨_, h.side', Finset.subset_insert _ _, hh⟩⟩
    · simp only [Finset.insert_nonempty, ↓reduceIte]
      refine Finset.one_lt_card_iff.mpr ⟨B, A, Finset.mem_filter.mpr ⟨hB, hsb.trans (by simp)⟩,
        Finset.mem_filter.mpr ⟨hA, hs.trans ?_⟩, hne⟩
      simp [Finset.insert_subset_iff]
  · have h₁ := Finset.card_le_univ ({x, d, a, b} : Finset X)
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hn.2.2, h.pair.xa, h.pair.xb]),
      Finset.card_insert_of_notMem (by simp [hn.1, hn.2.1]), Finset.card_pair h.pair.ab] at h₁
    have := card_add_one_of_deletesTo hd.1
    exact h.pair.save hf hA hx hs hd hd' (by omega)

namespace Queries

variable {Γ : Context} {u v y z : Term Γ Leaf}

theorem loopEnd (hu : Name Γ u) (hv : Name Γ v) (hy : Name Γ y) (hz : Name Γ z) :
    Test Γ (fun I e => LoopEnd I.T I.T' (u I e) (v I e) (y I e) (z I e)) := by
  have hk := ((pair hy hz).insert hv).insert hu
  have h₁ := (hv.mem ((pair hy hu).insert hz)).not
  have h₂ := (hk.edge true).and ((hk.edge false).and ((pair hv hu).edge false))
  refine ((endPair hu hy hz).and (h₁.and h₂)).congr fun _ _ => ?_
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, c, d, e⟩

end Queries

open Queries

def loopTest : LeafTest := fun I x => ∃ d a b, LoopEnd I.T I.T' x d a b

theorem loopTest_sound : (dropRule 1 loopTest).Sound := by
  apply dropRule_sound
  rintro I J x e ⟨d, a, b, h⟩ hd hd'
  exact h.maf_eq hd hd'

theorem loopTest_simpl : ∃ f, (dropRule 1 loopTest).SImpl f := by
  refine test_drop 1 ?_ ?_
  · unfold loopTest
    apply exLeaf
    apply exLeaf
    apply exLeaf
    let Γ := Queries.bind initial taxa
    exact loopEnd ((((here initial).up taxa).up taxa).up taxa) (((here Γ).up taxa).up taxa)
      ((here (Queries.bind Γ taxa)).up taxa) (here _)
  · rintro I x ⟨d, a, b, h⟩
    have := Finset.card_le_univ ({x, a, b} : Finset (Fin I.m))
    rw [Finset.card_insert_of_notMem (by simp [h.pair.xa, h.pair.xb]),
      Finset.card_pair h.pair.ab, Fintype.card_fin] at this
    omega

def loopRule : Rule := (dropRule 1 loopTest).union (dropRule 1 loopTest).exchange

theorem loopRule_both : loopRule.Sound ∧ ∃ f, loopRule.SImpl f := by
  obtain ⟨f, hf⟩ := loopTest_simpl
  exact ⟨loopTest_sound.union loopTest_sound.exchange, _, hf.union hf.exchange⟩

end WantedExt.Biology.TBRKernelWanted.Kernel
