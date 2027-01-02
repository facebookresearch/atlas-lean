/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelIncome

/-!
# A leaf between two broken links

If deleting a leaf creates common cherries, any singleton part at one of their leaves can
be absorbed after the deletion. This applies in particular to a chain broken on each side
of the middle leaf, with a two-leaf segment at either end.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {T T' : UnrootedBinaryTree X} {U U' : UnrootedBinaryTree Y} {x a b c d : X} {e : Y ↪ X}
  {F : Finpartition (Finset.univ : Finset X)} {A : Finset X}

theorem forest_off_singleton (hf : IsAgreementForest T T' F) (hx : {x} ∈ F.parts) :
    IsForestFamilyOff T T' x (F.parts.erase {x}) := by
  rw [isAgreementForest_iff] at hf
  constructor
  · intro A ha B hb hne
    exact F.disjoint (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hne
  · intro y hy
    obtain ⟨A, ha, hm⟩ := F.exists_mem (Finset.mem_univ y)
    exact ⟨A, Finset.mem_erase.mpr ⟨fun he => hy (Finset.mem_singleton.mp (he ▸ hm)), ha⟩, hm⟩
  · intro A ha
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
    exact Finset.disjoint_singleton_right.mp (F.disjoint hm hx hne)
  · exact fun A ha => F.nonempty_of_mem_parts (Finset.mem_of_mem_erase ha)
  · exact fun A ha => quartetsAgree_iff_pairsAgree.mp (hf.1 A (Finset.mem_of_mem_erase ha))
  · exact fun A ha B hb => hf.2 A (Finset.mem_of_mem_erase ha) B (Finset.mem_of_mem_erase hb)

theorem save_cherry (hf : IsAgreementForest T T' F) (hx : {x} ∈ F.parts)
    (hne : x ≠ a) (h : {x, a} ∈ edgeSplits T) (h' : {x, a} ∈ edgeSplits T') :
    mafNumber T T' + 2 ≤ F.parts.card := by
  have hp := forest_off_singleton hf hx
  obtain ⟨B, hb, ha⟩ := hp.cover a hne.symm
  have hag := pairsAgree_insert_cherry h h' ha (hp.notMem B hb) (hp.agree B hb)
  have hm : ∀ D ∈ F.parts.erase {x}, ¬Disjoint D (insert x B) → D ⊆ insert x B := by
    intro D hd hdis
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp hdis
    have hzB := (Finset.mem_insert.mp hz').resolve_left fun e => hp.notMem D hd (e ▸ hz)
    rw [hp.eq_of_mem hd hb hz hzB]
    exact Finset.subset_insert _ _
  have hs : ∀ D ∈ F.parts.erase {x}, Disjoint D (insert x B) →
      Separates T (insert x B) D ∧ Separates T' (insert x B) D := by
    intro D hd hdis
    have hna : a ∉ D := fun he => Finset.disjoint_left.mp hdis he (Finset.mem_insert_of_mem ha)
    have hne : B ≠ D := fun e => hna (e ▸ ha)
    obtain ⟨h₁, h₂⟩ := hp.sep B hb D hd hne
    exact ⟨separates_insert_cherry h ha (hp.notMem D hd) hna (hp.ne D hd) h₁,
      separates_insert_cherry h' ha (hp.notMem D hd) hna (hp.ne D hd) h₂⟩
  obtain ⟨Q, hQ, hq⟩ := hp.replace (Finset.mem_insert_self x B) hag hm
    ⟨B, hb, Finset.subset_insert _ _⟩ hs
  rw [Finset.card_erase_of_mem hx] at hq
  have := hQ.mafNumber_succ_le
  omega

theorem trace_pair (hd : DeletesTo T x e U) {i j : Y} (hout : ∃ y : Y, y ≠ i ∧ y ≠ j)
    {S : Finset X} (hs : S ∈ edgeSplits T) (he : S.erase x = {e i, e j}) :
    {i, j} ∈ edgeSplits U := by
  obtain ⟨y, hy, hy'⟩ := hout
  exact (hd.2 _).mpr ⟨by simp, ⟨y, by simp [hy, hy']⟩, S, hs, by simp [he]⟩

structure EndPair (T T' : UnrootedBinaryTree X) (x a b : X) : Prop where
  xa : x ≠ a
  xb : x ≠ b
  ab : a ≠ b
  edge : {a, x} ∈ edgeSplits T
  triple : {b, a, x} ∈ edgeSplits T
  pair : {a, b} ∈ edgeSplits T'

/- If the part containing `x` exits the triple, at least one of the two other leaves is
on its own. -/
theorem EndPair.singleton (h : EndPair T T' x a b) (hf : IsAgreementForest T T' F)
    (ha : A ∈ F.parts) (hx : x ∈ A) (hout : ¬ A ⊆ {b, a, x}) :
    {a} ∈ F.parts ∨ {b} ∈ F.parts := by
  obtain ⟨z, hz, hzo⟩ := Finset.not_subset.mp hout
  rw [isAgreementForest_iff] at hf
  have hz₁ : z ∉ ({a, x} : Finset X) := fun he => hzo (Finset.mem_insert_of_mem he)
  have hz₂ : z ∉ ({a, b} : Finset X) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzo ⊢
    exact ⟨hzo.2.1, hzo.1⟩
  have hb : b ∉ ({a, x} : Finset X) := by simp [h.ab.symm, h.xb.symm]
  have hxa : x ∈ ({a, x} : Finset X) := by simp
  have one : ∀ {w : X} {D : Finset X}, D ∈ edgeSplits T → insert w D ∈ edgeSplits T →
      w ∉ D → x ∈ D → z ∉ insert w D → w ∉ A → {w} ∈ F.parts := by
    intro w D hd he hn hm hzo' hnA
    obtain ⟨B, hB, hw⟩ := F.exists_mem (Finset.mem_univ w)
    have hne : B ≠ A := fun e => hnA (e ▸ hw)
    have h₁ := between_part (hf.2 B hB A ha hne).1 (P₀ := D) (Q₀ := insert w D)
      (fun _ _ => hd) (fun _ _ => he) (Finset.subset_insert _ _)
      (fun _ hv hv' => (Finset.mem_insert.mp hv).resolve_right hv') hn
      (Finset.mem_insert_self _ _) hw hx hm hz hzo'
    rwa [← Finset.Subset.antisymm h₁ (Finset.singleton_subset_iff.mpr hw)]
  by_cases haw : a ∈ A
  · right
    refine one h.edge h.triple hb hxa hzo fun hbw => ?_
    have hag := quartetsAgree_iff_pairsAgree.mp (hf.1 A ha)
    exact hag.not_four h.edge h.pair (by simp) (by simp) hxa (by simp [h.xa, h.xb])
      hb (by simp) hz₁ hz₂ haw hx hbw hz
  · exact Or.inl (one (singleton_mem_edgeSplits T x) h.edge (by simp [h.xa.symm])
      (by simp) hz₁ haw)

theorem EndPair.save (h : EndPair T T' x a b) (hf : IsAgreementForest T T' F)
    (ha : A ∈ F.parts) (hx : x ∈ A) (hout : ¬ A ⊆ {b, a, x})
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') (hn : 3 ≤ Fintype.card Y) :
    mafNumber U U' + 2 ≤ F.parts.card := by
  obtain ⟨i, hi⟩ := (hd.1 a).mp h.xa.symm
  obtain ⟨j, hj⟩ := (hd.1 b).mp h.xb.symm
  have hij : i ≠ j := fun he => h.ab (by rw [← hi, ← hj, he])
  have hex : ∃ y : Y, y ≠ i ∧ y ≠ j := by
    have hlt : ¬ Finset.univ ⊆ ({i, j} : Finset Y) := by
      intro hsub
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at this
      omega
    obtain ⟨y, -, hy⟩ := Finset.not_subset.mp hlt
    exact ⟨y, by simpa using hy⟩
  have hu := trace_pair hd hex h.triple (by
    ext z
    by_cases hz : z = x <;> simp [hi, hj, hz, h.xa, h.xb, or_comm])
  have hu' := trace_pair hd' hex h.pair (by simp [hi, hj, h.xa, h.xb])
  obtain ⟨G, hg, hc, hsg⟩ := forest_of_deletesTo hd hd' hf
  rcases h.singleton hf ha hx hout with h₁ | h₂
  · exact (save_cherry hg (hsg i (by rwa [hi])) hij hu hu').trans hc
  · rw [Finset.pair_comm i j] at hu hu'
    exact (save_cherry hg (hsg j (by rwa [hj])) hij.symm hu hu').trans hc

structure DoubleLink (T T' : UnrootedBinaryTree X) (x a b c d : X) : Prop where
  left : EndPair T T' x a b
  right : EndPair T' T x c d
  disj : Disjoint ({a, b} : Finset X) {c, d}

theorem DoubleLink.maf_eq (h : DoubleLink T T' x a b c d)
    (hd : DeletesTo T x e U) (hd' : DeletesTo T' x e U') :
    mafNumber T T' = mafNumber U U' + 1 := by
  have hn : 3 ≤ Fintype.card Y := by
    have h₁ : ({a, b} ∪ {c, d} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint h.disj, Finset.card_pair h.left.ab,
      Finset.card_pair h.right.ab] at h₁
    have := card_add_one_of_deletesTo hd.1
    omega
  refine le_antisymm (mafNumber_le_succ_of_deletesTo hd hd') ?_
  obtain ⟨F, hf, hcard⟩ := optimal T T'
  obtain ⟨A, ha, hx⟩ := F.exists_mem (Finset.mem_univ x)
  suffices mafNumber U U' + 2 ≤ F.parts.card by omega
  by_cases h₁ : A ⊆ {b, a, x}
  · by_cases h₂ : A ⊆ {d, c, x}
    · have hA : A ⊆ {x} := by
        intro z hz
        by_contra hz'
        have he := h₁ hz
        have he' := h₂ hz
        have hleft : z ∈ ({a, b} : Finset X) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he hz' ⊢
          tauto
        refine Finset.disjoint_left.mp h.disj hleft ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at he' hz' ⊢
        tauto
      exact mafNumber_decrease_of_parts hd hd' hf (C := ∅)
        (pairsAgree_of_card_le_three (by simp)) (by simp)
        (by simpa using (show 1 ≤ (F.parts.filter (· ⊆ ({x} : Finset X))).card from
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨ha, hA⟩⟩))
    · have hrev : IsAgreementForest T' T F := by
        rw [isAgreementForest_iff] at hf ⊢
        exact ⟨fun B hb => quartetsAgree_iff_pairsAgree.mpr
          (quartetsAgree_iff_pairsAgree.mp (hf.1 B hb)).symm,
          fun B hb D hD hne => (hf.2 B hb D hD hne).symm⟩
      rw [(mafNumber_isMetric U U' U).2.1]
      exact h.right.save hrev ha hx h₂ hd' hd hn
  · exact h.left.save hf ha hx h₁ hd hd' hn

end WantedExt.Biology.TBRKernelWanted.Kernel
