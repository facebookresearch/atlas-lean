/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for leakage-minimizing data splitting

Concrete checks of the dataset sums, the leakage, the constraints, the encoded instances, the
decision problem, the dataset of a graph and the PARTITION gadget of
`Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

open Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
open MetaMathlibExt Finset

/-- Three elements with entity types `0, 0, 1`, cardinalities `1, 2, 3`, classes `{0}`,
`{0, 1}` and `{1}`, similarity `1` on the diagonal and `1 / 2` off it. -/
noncomputable def toy : Dataset where
  size := 3
  type := ![0, 0, 1]
  card := ![1, 2, 3]
  classes := ![{0}, {0, 1}, {1}]
  sim x y := if x = y then 1 else 1 / 2

/-- Element `0` in fold `0`, elements `1` and `2` in fold `1`. -/
def split₁ : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Elements `0` and `2` in fold `0`, element `1` in fold `1`. -/
def split₂ : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Equal split fractions for two folds. -/
noncomputable def halves : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-! ### Sums over the dataset -/

theorem typeTotal_zero : toy.typeTotal 0 = 3 := by decide

example : toy.typeTotal 1 = 3 := by decide

example : toy.typeTotal 2 = 0 := by decide

theorem classTotal_zero_zero : toy.classTotal 0 0 = 3 := by decide

theorem classTotal_zero_one : toy.classTotal 0 1 = 2 := by decide

example : toy.classTotal 1 1 = 3 := by decide

theorem fold₁_zero : toy.foldTypeTotal split₁ 0 0 = 1 := by decide

theorem fold₁_one : toy.foldTypeTotal split₁ 1 0 = 2 := by decide

theorem fold₁_type_one : toy.foldTypeTotal split₁ 0 1 = 0 := by decide

theorem fold₂_zero : toy.foldTypeTotal split₂ 0 0 = 1 := by decide

theorem fold₂_one : toy.foldTypeTotal split₂ 1 0 = 2 := by decide

theorem classFold₁_zero : toy.foldClassTotal split₁ 0 0 0 = 1 := by decide

theorem classFold₁_one : toy.foldClassTotal split₁ 1 0 0 = 2 := by decide

theorem classFold₁_class_one : toy.foldClassTotal split₁ 0 0 1 = 0 := by decide

example : toy.foldClassTotal split₁ 1 0 1 = 2 := by decide

theorem classFold₂_zero : toy.foldClassTotal split₂ 0 0 0 = 1 := by decide

theorem classFold₂_one : toy.foldClassTotal split₂ 1 0 0 = 2 := by decide

example : ∑ i, toy.foldTypeTotal split₂ i 0 = toy.typeTotal 0 :=
  toy.sum_foldTypeTotal split₂ 0

/-! ### Leakage -/

theorem leakage_split₁ : toy.leakage split₁ = 5 / 2 := by
  change (∑ p ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2),
    if split₁ p.1 = split₁ p.2 then (0 : ℝ) else
      toy.sim p.1 p.2 * toy.card p.1 * toy.card p.2) = 5 / 2
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, toy, split₁]
  norm_num

theorem leakage_split₂ : toy.leakage split₂ = 4 := by
  change (∑ p ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2),
    if split₂ p.1 = split₂ p.2 then (0 : ℝ) else
      toy.sim p.1 p.2 * toy.card p.1 * toy.card p.2) = 4
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, toy, split₂]
  norm_num

theorem leakage_nonneg (π : Fin toy.size → Fin 2) : 0 ≤ toy.leakage π := by
  unfold Dataset.leakage
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact le_refl 0
  · simp only [toy]
    split_ifs <;> positivity

/-! ### Constraints -/

theorem size₁ : toy.SatisfiesSizeConstraints 1 halves (1 / 2) split₁ := by
  intro i r hr
  obtain rfl : r = 0 := by omega
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [typeTotal_zero, fold₁_zero, fold₁_one, halves] <;> norm_num

example : ¬ toy.SatisfiesSizeConstraints 2 halves (1 / 2) split₁ := by
  intro h
  have := h 0 1 (by norm_num)
  rw [fold₁_type_one, show toy.typeTotal 1 = 3 by decide] at this
  simp only [halves] at this
  norm_num at this

theorem strat₁ : toy.SatisfiesStratificationConstraints 1 1 halves (1 / 2) split₁ := by
  intro i r hr c hc
  obtain rfl : r = 0 := by omega
  obtain rfl : c = 0 := by omega
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [classTotal_zero_zero, classFold₁_zero, classFold₁_one, halves] <;> norm_num

example : ¬ toy.SatisfiesStratificationConstraints 1 2 halves (1 / 2) split₁ := by
  intro h
  have := h 0 0 (by norm_num) 1 (by norm_num)
  rw [classTotal_zero_one, classFold₁_class_one] at this
  simp only [halves] at this
  norm_num at this

theorem feasible₁ : toy.IsFeasibleSplit 1 1 halves (1 / 2) (1 / 2) split₁ := ⟨size₁, strat₁⟩

theorem feasible₂ : toy.IsFeasibleSplit 1 1 halves (1 / 2) (1 / 2) split₂ := by
  refine ⟨fun i r hr => ?_, fun i r hr c hc => ?_⟩
  · obtain rfl : r = 0 := by omega
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [typeTotal_zero, fold₂_zero, fold₂_one, halves] <;> norm_num
  · obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [classTotal_zero_zero, classFold₂_zero, classFold₂_one, halves] <;> norm_num

example : ¬ toy.IsOptimalSplit 1 1 halves (1 / 2) (1 / 2) split₂ := by
  intro h
  have := h.2 split₁ feasible₁
  rw [leakage_split₁, leakage_split₂] at this
  norm_num at this

example : toy.HasFeasibleSplitWithin 1 1 halves (1 / 2) (1 / 2) (5 / 2) :=
  ⟨split₁, feasible₁, leakage_split₁.le⟩

example : ¬ toy.HasFeasibleSplitWithin 1 1 halves (1 / 2) (1 / 2) (-1) := by
  rintro ⟨π, -, hπ⟩
  linarith [leakage_nonneg π]

example : toy.IsValid 2 2 := by
  unfold Dataset.IsValid
  decide

example : ¬ toy.IsValid 1 2 := by
  unfold Dataset.IsValid
  decide

example : ValidParameters halves (1 / 2) (1 / 2) := by
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  · simp only [halves]
    norm_num
  · simp only [halves]
    norm_num
  · simp [halves, Fin.sum_univ_succ]
    norm_num

example : ¬ ValidParameters (![1, 0] : Fin 2 → ℝ) 0 0 := by
  intro h
  have := (h.1 1).1
  simp at this

/-! ### One class -/

/-- Two unit elements of entity type `0` and class `0`, similarity `0`. -/
noncomputable def oneClass : Dataset where
  size := 2
  type _ := 0
  card _ := 1
  classes _ := {0}
  sim _ _ := 0

example (π : Fin oneClass.size → Fin 2) :
    oneClass.IsFeasibleSplit 1 3 halves 0 0 π ↔ oneClass.IsFeasibleSplit 1 1 halves 0 0 π :=
  oneClass.isFeasibleSplit_iff_of_isValid_one
    (fun _ => ⟨Nat.one_pos, le_refl 1, by simp [oneClass]⟩) (by norm_num) halves 0 0 π

/-! ### Encoded instances and the decision problem -/

example : EncodedRat.val (true, 3, 4) = -3 / 4 := by
  simp [EncodedRat.val]
  norm_num

example : EncodedRat.val (false, 5, 0) = 0 := by
  simp [EncodedRat.val]

/-- Two unit elements of entity type `0` and class `0` with similarity `1`, split fractions
`1 / 2`, tolerances `0` and threshold `1`. -/
def pairInst : DataSAILInstance :=
  ([(0, 1, [0]), (0, 1, [0])], [[(false, 0, 1), (false, 1, 1)], [(false, 1, 1), (false, 0, 1)]],
    [(false, 1, 2), (false, 1, 2)], (false, 0, 1), (false, 0, 1), (false, 1, 1))

/-- `pairInst` with the denominator of its tolerance `ε` set to `0`. -/
def badInst : DataSAILInstance :=
  (pairInst.1, pairInst.2.1, pairInst.2.2.1, (false, 0, 0), (false, 0, 1), (false, 1, 1))

/-- The split of `pairInst` with one element in each fold. -/
def pairSplit : Fin 2 → Fin 2 := ![0, 1]

example : pairInst.toDataset.size = 2 := rfl

example : pairInst.toDataset.card ⟨1, by decide⟩ = 1 := rfl

example : pairInst.toDataset.classes ⟨0, by decide⟩ = {0} := rfl

example : pairInst.toDataset.sim ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  simp [DataSAILInstance.toDataset, pairInst, EncodedRat.val]

example : pairInst.fractions 2 1 = 1 / 2 := by
  simp [DataSAILInstance.fractions, pairInst, EncodedRat.val]

theorem pairInst_fractions : pairInst.fractions 2 = halves := by
  funext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp [DataSAILInstance.fractions, pairInst, EncodedRat.val, halves]

theorem pairInst_wellFormed : pairInst.WellFormed 2 1 1 := by
  refine ⟨by decide, rfl, by decide, rfl, by decide, Nat.one_pos, Nat.one_pos, Nat.one_pos, ?_⟩
  rw [pairInst_fractions]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [halves]
    norm_num
  · simp only [halves]
    norm_num
  · simp [halves, Fin.sum_univ_succ]
    norm_num
  · simp [pairInst, EncodedRat.val]

theorem pairInst_feasible : pairInst.Feasible 2 1 1 := by
  have ht : pairInst.toDataset.typeTotal 0 = 2 := by decide
  have hf0 : pairInst.toDataset.foldTypeTotal pairSplit 0 0 = 1 := by decide
  have hf1 : pairInst.toDataset.foldTypeTotal pairSplit 1 0 = 1 := by decide
  have hc : pairInst.toDataset.classTotal 0 0 = 2 := by decide
  have hg0 : pairInst.toDataset.foldClassTotal pairSplit 0 0 0 = 1 := by decide
  have hg1 : pairInst.toDataset.foldClassTotal pairSplit 1 0 0 = 1 := by decide
  have hε : EncodedRat.val pairInst.2.2.2.1 = 0 := by simp [pairInst, EncodedRat.val]
  have hδ : EncodedRat.val pairInst.2.2.2.2.1 = 0 := by simp [pairInst, EncodedRat.val]
  unfold DataSAILInstance.Feasible
  rw [pairInst_fractions]
  refine ⟨pairSplit, ⟨fun i r hr => ?_, fun i r hr c hc' => ?_⟩, ?_⟩
  · obtain rfl : r = 0 := by omega
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [ht, hf0, hf1, halves, hε] <;> norm_num
  · obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [hc, hg0, hg1, halves, hδ] <;> norm_num
  · change (∑ p ∈ (univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2),
      if pairSplit p.1 = pairSplit p.2 then (0 : ℝ) else
        pairInst.toDataset.sim p.1 p.2 * pairInst.toDataset.card p.1 *
          pairInst.toDataset.card p.2) ≤ EncodedRat.val pairInst.2.2.2.2.2
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, DataSAILInstance.toDataset, pairInst, pairSplit, EncodedRat.val]

example : dataSAILDec 2 1 1 (BitstringEncoding.bitEncode pairInst) = true :=
  (dataSAILDec_bitEncode 2 1 1 pairInst).mpr ⟨pairInst_wellFormed, pairInst_feasible⟩

example : dataSAILDec 2 1 1 (BitstringEncoding.bitEncode badInst) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := ((dataSAILDec_bitEncode 2 1 1 badInst).mp h).1.2.2.2.2.2.1
  simp [badInst] at this

/-! ### The dataset of a graph -/

/-- The complete graph on four vertices. -/
abbrev K4 : SimpleGraph (Fin 4) := ⊤

/-- The split `0, 0, 1, 1` of four vertices. -/
def halvesSplit : Fin 4 → Fin 2 := ![0, 0, 1, 1]

example : (graphDataset K4).card ⟨3, by decide⟩ = 1 := rfl

example : (graphDataset K4).classes ⟨3, by decide⟩ = {0} := rfl

example : (graphDataset K4).sim ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by
  simp [graphDataset]

example : (graphDataset (⊥ : SimpleGraph (Fin 4))).sim ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
  simp [graphDataset]

theorem cutSize_halvesSplit : cutSize K4 halvesSplit = 4 := by
  decide

example : cutSize K4 (![0, 0, 0, 1] : Fin 4 → Fin 2) = 3 := by
  decide

example : cutSize (⊥ : SimpleGraph (Fin 4)) halvesSplit = 0 := by
  decide

example : (graphDataset K4).leakage halvesSplit = 4 := by
  rw [leakage_graphDataset, cutSize_halvesSplit]
  norm_num

theorem isBalanced_halvesSplit : IsBalanced 2 halvesSplit := by
  unfold IsBalanced
  decide

example : ¬ IsBalanced 2 (![0, 0, 0, 1] : Fin 4 → Fin 2) := by
  unfold IsBalanced
  decide

example : (graphDataset K4).SatisfiesSizeConstraints 1 (fun _ => ((2 : ℕ) : ℝ)⁻¹) 0
    halvesSplit :=
  (satisfiesSizeConstraints_graphDataset_iff K4 (by norm_num) (by norm_num : 4 = 2 * 2)
    halvesSplit).mpr isBalanced_halvesSplit

example : ¬ (graphDataset K4).SatisfiesSizeConstraints 1 (fun _ => ((2 : ℕ) : ℝ)⁻¹) 0
    (![0, 0, 0, 1] : Fin 4 → Fin 2) := by
  rw [satisfiesSizeConstraints_graphDataset_iff K4 (by norm_num) (by norm_num : 4 = 2 * 2)]
  unfold IsBalanced
  decide

example : (graphDataset K4).IsOptimalSplit 1 1 (fun _ => ((2 : ℕ) : ℝ)⁻¹) 0 1 halvesSplit := by
  rw [isOptimalSplit_graphDataset_iff K4 (by norm_num) (by norm_num : 4 = 2 * 2)]
  refine ⟨isBalanced_halvesSplit, ?_⟩
  rw [cutSize_halvesSplit]
  unfold IsBalanced
  decide

/-! ### The PARTITION gadget -/

example : partitionGadgetCards 3 [1, 0, 1] = [2, 2, 2] := by decide

example : partitionGadgetCards 2 [3, 0, 1] = [6, 2] := by decide

example : partitionGadgetCards 4 [0, 0] = [] := by decide

example : (fromPartition 2 [1, 1]).1 = [(0, 2, []), (0, 2, [])] := by decide

example : (fromPartition 3 [1, 1]).2.2.1 = [(false, 1, 3), (false, 1, 3), (false, 1, 3)] := by
  decide

example : dataSAILDec 3 1 1 (BitstringEncoding.bitEncode (fromPartition 3 [1, 1])) = true := by
  rw [dataSAILDec_fromPartition 1 (by norm_num) (by norm_num),
    Complexity.NPComplete.Partition.partitionDec_bitEncode]
  exact ⟨[1], by simp, by simp⟩

example : dataSAILDec 2 2 1 (BitstringEncoding.bitEncode (fromPartition 2 [1, 2])) = false := by
  rw [dataSAILDec_fromPartition 1 (by norm_num) (by norm_num), Bool.eq_false_iff]
  intro h
  rw [Complexity.NPComplete.Partition.partitionDec_bitEncode] at h
  obtain ⟨s, hs, he⟩ := h
  have hle : s.sum ≤ 3 := by simpa using hs.sum_le_sum (fun _ _ => Nat.zero_le _)
  simp only [List.sum_cons, List.sum_nil] at he
  omega

end DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
