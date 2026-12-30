/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CloseLeafLinks
import MathlibExt.Combinatorics.UniversalCycles.BlockPacking

/-!
# Exact per-owner decomposition of the difference between consecutive states
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **The owner's local label.** At depth $j$, an owner belongs to its assigned
fine cohort with the very same physical label.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex
links)][glockJoosKuhnOsthus2020]. -/
@[expose] public def ownerLabel {I : Type*} [Fintype I] (key : I → ℕ) (j : ℕ) (i : I) :
    ↥(cutCohort Finset.univ key (ownerBatch key j i)) :=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

/-- **Physical paired bulk at one depth.** Read owner $i$ in its unique batch at
$j$ and map that bulk from its block chart into the ambient alphabet.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
@[expose] public def stageBulk {I W : Type*} [Fintype I] [DecidableEq W] {r : ℕ} {Y : Finset W}
    {num : W → ℕ} {key : I → ℕ} (c : CutLedger r (fun b ↦ cutBlock Y num b 0)
      (cutCohort Finset.univ key)) (j : ℕ) (i : I) :=
  let b := ownerBatch key j i
  (c.bulk j b (ownerLabel key j i)).image (Finset.image (c.chart b))

/-- **Actual forward words of an owner and depth.** Project the recorded rows of
owner $i$ at $j$ onto their forward words, without selecting new paths.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
@[expose] public def stageWords {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    {r : ℕ} {Y : Finset W} {num : W → ℕ} {key : I → ℕ} (c : CutLedger r
      (fun b ↦ cutBlock Y num b 0) (cutCohort Finset.univ key)) (j : ℕ) (i : I) :=
  let b := ownerBatch key j i
  ((c.rows j b).filter fun z ↦ z.1 = ownerLabel key j i).image fun z ↦ z.2.1

/-- **Exact split at each executed depth.** With exterior tags outside $Y$, the
removed part of an owner's actual link is the disjoint union of the paired bulk and
the windows of its disjoint ordinary forward words. These are the recorded words
of that run, and the next link is a subfamily of the preceding one.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link partitions; exact
per-owner accounting)][glockJoosKuhnOsthus2020]. -/
public theorem owner_stage_split {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    {r u L : ℕ} {Y : Finset W} {key : I → ℕ} {num : W → ℕ} (x : I ↪ W) (out : ∀ i, x i ∉ Y)
    (c : CutLedger r (fun b ↦ cutBlock Y num b 0) (cutCohort Finset.univ key))
    {G : Finset (Finset W)} (valid : c.Valid u L (cutStage L) (fun b ↦ cutBlock Y num b 1)
      (fun b ↦ cutBlock Y num b 1 \ cutBlock Y num b 2) x G) {j : ℕ} (jl : j < L) (i : I) :
    let H := fun z ↦ vertexLink (c.state z) (x i)
    let B := stageBulk c j i
    let R := stageWords c j i
    let F := pathCopy (V := W) r (r + 1)
    HasPairedPathPartition r B ∧ (↑R : Set (Fin (r + (r + 1) - 1) ↪ W)).PairwiseDisjoint F ∧
      Disjoint B (R.biUnion F) ∧ B ∪ R.biUnion F = H j \ H (j+1) ∧ H (j+1) ⊆ H j := by
  classical
  intro H B R F
  let A := cutCohort (Finset.univ : Finset I) key
  let b := ownerBatch key j i
  let used (k : ℕ × ℕ) := cutUsed r (c.chart k) (cohortTag x (A k)) (c.bulk j k) (c.rows j k)
  obtain ⟨active,_,unique,_⟩ := owner_batch_facts Finset.univ Y num key jl (Finset.mem_univ i)
  have step := valid.2.2 j jl
  have loc := step.2 b active
  have eq : vertexLink ((cutStage L j).biUnion used) (x i) = vertexLink (used b) (x i) := by
    ext f; constructor
    · intro h; obtain ⟨away,hit⟩ := mem_vertexLink.mp h
      obtain ⟨k,hk,z⟩ := Finset.mem_biUnion.mp hit
      have zone := (Finset.mem_inter.mp ((step.2 k hk).2.2.2.1 z)).1
      have coord := (mem_owned_link (P := A k) (K := fun _ ↦ (cutBlock Y num k 0).powersetCard r)
        (out i) (fun _ _ _ hf ↦ (Finset.mem_powersetCard.mp hf).1.trans
          (Finset.filter_subset ..))).mp (mem_vertexLink.mpr ⟨away,zone⟩)
      have kb : k = b := unique k hk coord.1
      subst k; exact mem_vertexLink.mpr ⟨away,z⟩
    · intro h; obtain ⟨away,hit⟩ := mem_vertexLink.mp h
      exact mem_vertexLink.mpr ⟨away,Finset.mem_biUnion.mpr ⟨b,active,hit⟩⟩
  have after : H (j+1) = H j \ vertexLink (used b) (x i) := by
    change vertexLink (c.state (j+1)) (x i) = _; rw [step.1,link_subtract,eq]
  have legal : vertexLink (used b) (x i) ⊆ H j := by
    intro e he; obtain ⟨away,hit⟩ := mem_vertexLink.mp he
    exact mem_vertexLink.mpr ⟨away,(Finset.mem_inter.mp (loc.2.2.2.1 hit)).2⟩
  have bOut (z : ↥(A b)) : cohortTag x (A b) z ∉ Finset.univ.image (c.chart b) := by
    rw [(valid.1 b).1]; exact fun h ↦ out z.val (Finset.mem_filter.mp h).1
  obtain ⟨split,apart,sep⟩ := cut_spent_link (c.chart b) (cohortTag x (A b)) (c.child b) _ _
    (c.bulk j b) (c.rows j b) bOut _ loc (ownerLabel key j i)
  let rows := (c.rows j b).filter fun z ↦ z.1 = ownerLabel key j i
  have exp : R.biUnion F = rows.biUnion (fun z ↦ F z.2.1) := Finset.image_biUnion
  have split' : vertexLink (used b) (x i) = B ∪ R.biUnion F := exp.symm ▸ split
  refine ⟨paired_partition_image (loc.1 (ownerLabel key j i)).1 _,?_,exp.symm ▸ apart,?_,
    after.symm ▸ Finset.sdiff_subset⟩
  · intro z hz w hw ne; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
    exact sep ha hb (fun eq ↦ ne (congrArg (fun q : CutRow r _ W ↦ q.2.1) eq))
  · rw [← split',after]; ext e
    have h : e ∈ vertexLink (used b) (x i) → e ∈ H j := fun hit ↦ legal hit
    simp only [Finset.mem_sdiff]; tauto

end MathlibExt.Combinatorics.UniversalCycles
