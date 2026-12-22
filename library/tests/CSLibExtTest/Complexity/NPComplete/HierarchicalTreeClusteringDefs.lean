/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HierarchicalTreeClusteringDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.HierarchicalTreeClustering

open Cslib.Bioinformatics.Phylogenetics.Splits (IsUltrametric)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HierarchicalTreeClusteringInstance) :
    hierarchicalTreeClusteringDec (bitEncode i) = true ↔
      WellFormed i ∧ HierarchicalTreeClusteringFeasible i := by
  simp [hierarchicalTreeClusteringDec, bitDecode_bitEncode]

/-- Two objects at dissimilarity `1`, with bound `1`. -/
private abbrev two : HierarchicalTreeClusteringInstance := ([[0, 1], [1, 0]], 1)

/-- Three objects with `w(0, 1) = w(1, 2) = 1` and `w(0, 2) = 3`, with bound `1`. -/
private abbrev three : HierarchicalTreeClusteringInstance := ([[0, 1, 3], [1, 0, 1], [3, 1, 0]], 1)

/-- `entry` reads a missing entry as `0`. -/
example : entry ([[0, 1]], 1) 1 5 = 0 := rfl

/-- The instance `two` is well formed. -/
example : WellFormed two := by unfold WellFormed; decide

/-- The instance `three` is well formed. -/
example : WellFormed three := by unfold WellFormed; decide

/-- On two objects, distance `1` between distinct objects is an ultrametric. -/
private theorem two_ultrametric :
    IsUltrametric (fun x y : Fin 2 => if x = y then (0 : ℝ) else 1) where
  symm x y := by fin_cases x <;> fin_cases y <;> simp
  self x := by simp
  pos x y h := by simp [h]
  three_point x y z := by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp

/-- The instance `two` is feasible: its own dissimilarity is an ultrametric, at cost `0`. -/
private theorem two_feasible : HierarchicalTreeClusteringFeasible two := by
  refine ⟨fun x y => if x = y then 0 else 1, two_ultrametric, ?_⟩
  simp [Finset.sum_filter, Fin.sum_univ_two, entry]

/-- The instance `three` is infeasible: an ultrametric has `u(0, 2) ≤ max (u(0, 1)) (u(1, 2))`,
so moving the three distances to one costs at least `2 > 1`. -/
private theorem three_not_feasible : ¬ HierarchicalTreeClusteringFeasible three := by
  rintro ⟨u, hu, hsum⟩
  have h3 := hu.three_point 0 1 2
  simp [Finset.sum_filter, Fin.sum_univ_three, entry] at hsum
  have a1 := le_abs_self (u 0 1 - 1)
  have a2 := neg_abs_le (u 0 2 - 3)
  have a3 := le_abs_self (u 1 2 - 1)
  have b1 := abs_nonneg (u 0 1 - 1)
  have b3 := abs_nonneg (u 1 2 - 1)
  rcases le_max_iff.mp h3 with h | h <;> linarith

/-- The decision problem accepts the encoding of `two`. -/
example : hierarchicalTreeClusteringDec (bitEncode two) = true := by
  have hw : WellFormed two := by unfold WellFormed; decide
  simp [hierarchicalTreeClusteringDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of `three`, a well-formed instance too far from every
ultrametric. -/
example : hierarchicalTreeClusteringDec (bitEncode three) = false := by
  simp [hierarchicalTreeClusteringDec, bitDecode_bitEncode, three_not_feasible]

/-- It rejects a malformed feasible instance: with bound `0` the ultrametric `two` still costs
nothing, and only the requirement `0 < K` rejects it. -/
example : HierarchicalTreeClusteringFeasible ([[0, 1], [1, 0]], 0) ∧
    hierarchicalTreeClusteringDec
      (bitEncode (([[0, 1], [1, 0]], 0) : HierarchicalTreeClusteringInstance)) = false := by
  have hw : ¬ WellFormed (([[0, 1], [1, 0]], 0) : HierarchicalTreeClusteringInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun x y => if x = y then 0 else 1, two_ultrametric, ?_⟩,
    by simp [hierarchicalTreeClusteringDec, bitDecode_bitEncode, hw]⟩
  simp [Finset.sum_filter, Fin.sum_univ_two, entry]

/-- Malformed: the matrix is not symmetric. -/
example : ¬ WellFormed (([[0, 1], [2, 0]], 1) : HierarchicalTreeClusteringInstance) := by
  unfold WellFormed; decide

/-- Malformed: a zero off the diagonal. -/
example : ¬ WellFormed (([[0, 0], [0, 0]], 1) : HierarchicalTreeClusteringInstance) := by
  unfold WellFormed; decide

/-- Malformed: a row of the wrong length. -/
example : ¬ WellFormed (([[0, 1], [1]], 1) : HierarchicalTreeClusteringInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : hierarchicalTreeClusteringDec [true] = false := by
  have h : bitDecode (α := HierarchicalTreeClusteringInstance) [true] = none := rfl
  simp [hierarchicalTreeClusteringDec, h]

end MetaMathlibExt.Complexity.NPComplete.HierarchicalTreeClustering
