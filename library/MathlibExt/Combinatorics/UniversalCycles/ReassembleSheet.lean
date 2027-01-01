/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LedgerPieces
import MathlibExt.Combinatorics.UniversalCycles.BlockPacking

/-!
# Telescoping the recorded paired bulks and ordinary words back to each original sheet
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Mixed decomposition of one sheet.** Its family $K$ is partitioned between
one paired bulk $B$ and the disjoint forward paths of a given finite collection of
ordinary words. The two parts are disjoint. No condition on the opposites of the
ordinary words is included in this definition.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
@[expose] public def MixedSheet {W : Type*} [DecidableEq W] (r : ℕ) (K B : Finset (Finset W))
    (R : Finset (Fin (r + (r + 1) - 1) ↪ W)) : Prop :=
  let F := pathCopy (V := W) r (r+1)
  HasPairedPathPartition r B ∧ (↑R : Set (Fin (r + (r + 1) - 1) ↪ W)).PairwiseDisjoint F ∧
    Disjoint B (R.biUnion F) ∧ B ∪ R.biUnion F = K

private theorem join {W : Type*} [Finite W] [DecidableEq W] {r : ℕ} (hr : 0 < r)
    {H K A B : Finset (Finset W)} {P Q : Finset (Fin (r + (r + 1) - 1) ↪ W)}
    (h : MixedSheet r H A P) (k : MixedSheet r K B Q) (dis : Disjoint H K) :
    MixedSheet r (H ∪ K) (A ∪ B) (P ∪ Q) := by
  classical
  let F := pathCopy (V := W) r (r+1)
  obtain ⟨ap,psep,splitH,eqH⟩ := h; obtain ⟨bp,qsep,splitK,eqK⟩ := k
  rw [← eqH,← eqK] at dis ⊢
  have cross := Finset.disjoint_union_left.mp dis
  obtain ⟨ab,aq⟩ := Finset.disjoint_union_right.mp cross.1
  obtain ⟨pb,pq⟩ := Finset.disjoint_union_right.mp cross.2
  let fw := Fintype.ofFinite W
  let nz : NeZero r := ⟨hr.ne'⟩
  refine ⟨(paired_path_grid_rule Unit r).2.1 _ _ ab ap bp,?_,?_,?_⟩
  · have other {i j} (hi : i ∈ P) (hj : j ∈ Q) : Disjoint (F i) (F j) := pq.mono
      (Finset.subset_biUnion_of_mem F hi) (Finset.subset_biUnion_of_mem F hj)
    intro i hi j hj ne; rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_union.mp hj).elim (fun h' ↦ psep hi h' ne) (other hi)
    · exact (Finset.mem_union.mp hj).elim (fun h' ↦ (other h' hi).symm) (fun h' ↦ qsep hi h' ne)
  · rw [Finset.union_biUnion]; exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨splitH,aq⟩,
        Finset.disjoint_union_right.mpr ⟨pb.symm,splitK⟩⟩
  · rw [Finset.union_biUnion]; ext; simp only [Finset.mem_union]; tauto

private theorem empty_bulk {W : Type*} [DecidableEq W] (r : ℕ) :
    HasPairedPathPartition r (∅ : Finset (Finset W)) := ⟨∅,by simp,by simp⟩

/-- **Reassembling the original sheet exactly.** Run on $K_i\setminus A_i$ at each
exterior tag and let the terminal words partition $A_i$ together with the actual
remaining link. The union of the recorded paired bulks and the union of the recorded
ordinary words, including the terminal words, give a mixed decomposition of $K_i$.
Ordinary words are not reselected when the depthwise decompositions are combined.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link partitions;
telescoping the actual cuts)][glockJoosKuhnOsthus2020]. -/
public theorem reassemble_link_sheet {I W : Type*} [Finite W] [Fintype I] [DecidableEq W]
    [DecidableEq I] {r u L : ℕ} (hr : 0 < r) (Y : Finset W) (num : W → ℕ) (key : I → ℕ)
    (x : I ↪ W) (K A : I → Finset (Finset W)) (out : ∀ i, x i ∉ Y)
    (sub : ∀ i, A i ⊆ K i) (area : ∀ i, K i ⊆ Y.powersetCard r)
    (c : CutLedger r (fun b ↦ cutBlock Y num b 0) (cutCohort Finset.univ key))
    (legal : c.Valid u L (cutStage L) (fun b ↦ cutBlock Y num b 1)
      (fun b ↦ cutBlock Y num b 1 \ cutBlock Y num b 2) x
        (ownedCones x Finset.univ K \ ownedCones x Finset.univ A))
    (words : I → Finset (Fin (r + (r + 1) - 1) ↪ W)) (terminal : ∀ i,
      (↑(words i) : Set (Fin (r + (r + 1) - 1) ↪ W)).PairwiseDisjoint (pathCopy r (r + 1)) ∧
      (words i).biUnion (pathCopy r (r + 1)) = A i ∪ vertexLink (c.state L) (x i)) (i : I) :
    MixedSheet r (K i) ((Finset.range L).biUnion fun j ↦ stageBulk c j i)
      (((Finset.range L).biUnion fun j ↦ stageWords c j i) ∪ words i) := by
  classical
  let H (j : ℕ) := vertexLink (c.state j) (x i)
  have start : H 0 = K i \ A i := by
    dsimp only [H]; rw [legal.2.1,link_subtract,owned_link_eq (Finset.mem_univ i) (out i)
      (fun j _ _ he ↦ (Finset.mem_powersetCard.mp (area j he)).1),
      owned_link_eq (Finset.mem_univ i) (out i) (fun j _ _ he ↦
        (Finset.mem_powersetCard.mp (area j (sub j he))).1)]
  have along (j : ℕ) (hj : j ≤ L) : H j ⊆ H 0 ∧ MixedSheet r (H 0 \ H j)
      ((Finset.range j).biUnion fun l ↦ stageBulk c l i)
      ((Finset.range j).biUnion fun l ↦ stageWords c l i) := by
    induction j with
    | zero => exact ⟨Finset.Subset.rfl,by simp [MixedSheet,empty_bulk]⟩
    | succ j ih =>
      obtain ⟨old,part⟩ := ih (by omega)
      obtain ⟨paired,apart,dis,eq,shrinks⟩ := owner_stage_split x out c legal (by omega : j < L) i
      have sep : Disjoint (H 0 \ H j) (H j \ H (j+1)) := Finset.sdiff_disjoint.mono_right
        Finset.sdiff_subset
      have next := join hr part (show MixedSheet r (H j \ H (j+1)) (stageBulk c j i)
        (stageWords c j i) from ⟨paired,apart,dis,eq⟩) sep
      have eq' : H 0 \ H j ∪ (H j \ H (j+1)) = H 0 \ H (j+1) := by
        ext e; have a : e ∈ H j → e ∈ H 0 := fun h ↦ old h
        have b : e ∈ H (j+1) → e ∈ H j := fun h ↦ shrinks h
        simp only [Finset.mem_union,Finset.mem_sdiff]; tauto
      rw [eq'] at next; refine ⟨shrinks.trans old,?_⟩
      simpa only [Finset.range_add_one,Finset.biUnion_insert,Finset.union_comm] using next
  obtain ⟨left,acc⟩ := along L le_rfl
  have last : MixedSheet r (A i ∪ H L) ∅ (words i) :=
    ⟨empty_bulk _,(terminal i).1,by simp,by rw [Finset.empty_union,(terminal i).2]⟩
  rw [start] at left acc
  have sep : Disjoint ((K i \ A i) \ H L) (A i ∪ H L) := Finset.disjoint_left.mpr fun e h he ↦
    (Finset.mem_union.mp he).elim (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
      (Finset.mem_sdiff.mp h).2
  have all := join hr acc last sep
  have eq : ((K i \ A i) \ H L) ∪ (A i ∪ H L) = K i := by
    ext e; have a : e ∈ A i → e ∈ K i := fun h ↦ sub i h
    have b : e ∈ H L → e ∈ K i \ A i := fun h ↦ left h
    simp only [Finset.mem_union,Finset.mem_sdiff] at b ⊢; tauto
  rwa [eq,Finset.union_empty] at all

end MathlibExt.Combinatorics.UniversalCycles
