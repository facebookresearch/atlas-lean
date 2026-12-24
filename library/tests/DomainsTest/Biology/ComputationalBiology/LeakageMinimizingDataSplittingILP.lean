/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplittingILP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the integer linear program for leakage-minimizing data splitting

Checks of `Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplittingILP` on small
instances: the size of the program; the objective at the point of a split, also when $\zeta$ is
raised to $1$ on a pair of weight $0$; four clusters of two elements each, with per-class
cardinalities `2, 2, 1, 1` for one class, where the split of the clusters into the first two and
the last two satisfies the stratification constraints of the dataset of clusters, whose class
sets are the unions of their members' class sets, while its point is neither feasible nor
optimal for the program on clusters and its unpacked split is not feasible, and where the point
of the alternating split of the clusters is optimal for the program on clusters with zero
cluster similarities and its unpacked split is feasible; and the rule for measured pairs on that
unpacked split.
-/

namespace DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplittingILP

open Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

/-! ### Size of the program -/

/-- The program for three elements and two folds has `9` variables. -/
example : Fintype.card (ILPVariable 3 2) = 9 := by
  rw [(card_ilpVariable 3 2).1]
  decide

/-- The program for three elements, two folds, one entity type and two classes has `15`
constraints, at most `44`. -/
example :
    Fintype.card (ILPConstraint 3 2 1 2) = 15 ∧ Fintype.card (ILPConstraint 3 2 1 2) ≤ 44 := by
  refine ⟨?_, ?_⟩
  · rw [(card_ilpConstraint 3 2 1 2).1]
    decide
  · exact (card_ilpConstraint 3 2 1 2).2 (by norm_num) (by norm_num)

/-! ### A three-element instance -/

/-- Three elements of one entity type with cardinalities `1, 1, 2`; elements `0` and `1` have
similarity `0`, elements `0` and `2` similarity `2`, and elements `1` and `2` similarity `5`
(symmetric, `0` on the diagonal). -/
private noncomputable def trio : Dataset where
  size := 3
  type _ := 0
  card := ![1, 1, 2]
  classes _ := {0}
  sim x y := if x.val + y.val = 2 ∧ x ≠ y then 2 else if x.val + y.val = 3 then 5 else 0

/-- Elements `0` and `1` in fold `0`, element `2` in fold `1`. -/
local notation "apart" => (![0, 0, 1] : Fin 3 → Fin 2)

private theorem trio_leakage_of_split : trio.leakage apart = 14 := by
  have hs : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by
    decide
  change (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2),
    if apart p.1 = apart p.2 then (0 : ℝ) else
      trio.sim p.1 p.2 * trio.card p.1 * trio.card p.2) = 14
  rw [hs]
  simp [trio]
  norm_num

/-- The objective at the point of `apart` is `14`. -/
example : trio.ilpObjective (ilpPoint apart) = 14 :=
  -- the objective at the point of `apart` is its leakage, `2 · 1 · 2 + 5 · 1 · 2`
  (Dataset.ilpObjective_ilpPoint trio apart).trans trio_leakage_of_split

/-- The objective at the point of `apart` with $\zeta$ raised to `1` on the pair `(0, 1)`, of
weight `0`, equals the objective at the point of `apart`. -/
example : trio.ilpObjective (Function.update (ilpPoint apart)
    (.inr ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩) 1) = trio.ilpObjective (ilpPoint apart) := by
  unfold Dataset.ilpObjective
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p = ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩
  · subst h
    simp [trio]
  · rw [Function.update_of_ne (by simpa using h)]

/-! ### Four clusters of two elements -/

/-- Eight elements of entity type `0` and cardinality `1`, with similarity `0`; elements `0`,
`1`, `2`, `3`, `4` and `6` have class `0`, elements `5` and `7` have no class. -/
private noncomputable def oct : Dataset where
  size := 8
  type _ := 0
  card _ := 1
  classes := ![{0}, {0}, {0}, {0}, {0}, ∅, {0}, ∅]
  sim _ _ := 0

/-- The clusters `{0, 1}`, `{2, 3}`, `{4, 5}` and `{6, 7}`. -/
local notation "pairsOf" => (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4)

/-- Clusters `0` and `1` in fold `0`, clusters `2` and `3` in fold `1`. -/
local notation "firstTwo" => (![0, 0, 1, 1] : Fin 4 → Fin 2)

/-- Clusters `0` and `2` in fold `0`, clusters `1` and `3` in fold `1`. -/
local notation "alternate" => (![0, 1, 0, 1] : Fin 4 → Fin 2)

/-- The per-class cardinalities of class `0` of the four clusters are `2, 2, 1, 1`. -/
example : (oct.clusterClassCard pairsOf 0 0, oct.clusterClassCard pairsOf 1 0,
    oct.clusterClassCard pairsOf 2 0, oct.clusterClassCard pairsOf 3 0) = (2, 2, 1, 1) := by
  decide

/-- The split `firstTwo` of the clusters satisfies the stratification constraints of the dataset
of clusters of `oct`, whose class sets are the unions of their members' class sets, for one
entity type, one class, two equal folds and $\delta = 0$. -/
example :
    (oct.clusterDataset pairsOf (fun _ => 0) (fun _ _ => 0)).SatisfiesStratificationConstraints
      1 1 (fun _ => 1 / 2) 0 firstTwo := by
  intro i r hr c hc
  obtain rfl : r = 0 := by omega
  obtain rfl : c = 0 := by omega
  have h0 : (oct.clusterDataset pairsOf (fun _ => 0) (fun _ _ => 0)).classTotal 0 0 = 8 := by
    decide
  have h1 : (oct.clusterDataset pairsOf (fun _ => 0) (fun _ _ => 0)).foldClassTotal firstTwo i 0 0
      = 4 := by
    fin_cases i <;> decide
  rw [h0, h1]
  norm_num

/-- The unpacked split of `firstTwo` is not feasible for one entity type, one class, two equal
folds and $\epsilon = \delta = 0$. -/
example : ¬ oct.IsFeasibleSplit 1 1 (fun _ => 1 / 2) 0 0 (firstTwo ∘ pairsOf) := by
  rintro ⟨-, h⟩
  -- fold `1` holds two of the six elements of class `0`
  have h' := h 1 0 (by norm_num) 0 (by norm_num)
  have h0 : oct.classTotal 0 0 = 6 := by decide
  have h1 : oct.foldClassTotal (firstTwo ∘ pairsOf) 1 0 0 = 2 := by decide
  rw [h0, h1] at h'
  norm_num at h'

/-- The point of `firstTwo` is not feasible for the program on clusters for one entity type, one
class, two equal folds and $\epsilon = \delta = 0$, and it is not optimal for that program with
zero cluster similarities. -/
example : ¬ oct.IsClusterILPFeasible pairsOf (fun _ => 0) 1 1 (fun _ => 1 / 2) 0 0
      (ilpPoint firstTwo) ∧
    ¬ oct.IsClusterILPOptimal pairsOf (fun _ => 0) (fun _ _ => 0) 1 1 (fun _ => 1 / 2) 0 0
      (ilpPoint firstTwo) := by
  have hnf : ¬ oct.IsClusterILPFeasible pairsOf (fun _ => 0) 1 1 (fun _ => 1 / 2) 0 0
      (ilpPoint firstTwo) := by
    rw [oct.isClusterILPFeasible_ilpPoint_iff pairsOf (fun _ => 0) (fun _ => rfl)]
    rintro ⟨-, h⟩
    -- fold `1` holds two of the six elements of class `0`
    have h' := h 1 0 (by norm_num) 0 (by norm_num)
    have h0 : oct.classTotal 0 0 = 6 := by decide
    have h1 : oct.foldClassTotal (firstTwo ∘ pairsOf) 1 0 0 = 2 := by decide
    rw [h0, h1] at h'
    norm_num at h'
  exact ⟨hnf, fun h => hnf h.1⟩

private theorem oct_feasible_alternate :
    oct.IsFeasibleSplit 1 1 (fun _ => 1 / 2) 0 0 (alternate ∘ pairsOf) := by
  have ht : oct.typeTotal 0 = 8 := by decide
  have hc : oct.classTotal 0 0 = 6 := by decide
  have hft : ∀ i, oct.foldTypeTotal (alternate ∘ pairsOf) i 0 = 4 := by
    intro i
    fin_cases i <;> decide
  have hfc : ∀ i, oct.foldClassTotal (alternate ∘ pairsOf) i 0 0 = 3 := by
    intro i
    fin_cases i <;> decide
  refine ⟨fun i r hr => ?_, fun i r hr c hc' => ?_⟩
  · obtain rfl : r = 0 := by omega
    rw [ht, hft]
    norm_num
  · obtain rfl : r = 0 := by omega
    obtain rfl : c = 0 := by omega
    rw [hc, hfc]
    norm_num

/-- The point of the alternating split `alternate` of the clusters is optimal for the program on
clusters for one entity type, one class, two equal folds, $\epsilon = \delta = 0$ and zero
cluster similarities, and the unpacked split of `alternate` is feasible. -/
example : oct.IsClusterILPOptimal pairsOf (fun _ => 0) (fun _ _ => 0) 1 1 (fun _ => 1 / 2) 0 0
      (ilpPoint alternate) ∧
    oct.IsFeasibleSplit 1 1 (fun _ => 1 / 2) 0 0 (alternate ∘ pairsOf) := by
  refine ⟨⟨(oct.isClusterILPFeasible_ilpPoint_iff pairsOf (fun _ => 0) (fun _ => rfl) 1 1 _ 0 0
    alternate).mpr oct_feasible_alternate, fun v' _ => ?_⟩, oct_feasible_alternate⟩
  simp [Dataset.ilpObjective]

/-- On the unpacked split of `alternate`, the measured pair `(0, 4)` is assigned to fold `0` and
the measured pair `(0, 2)` is discarded. -/
example : measuredPairFold (alternate ∘ pairsOf) (0, 4) = some 0 ∧
    measuredPairFold (alternate ∘ pairsOf) (0, 2) = none := by
  decide

end DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplittingILP
