/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalCells
import CSLibExtTest.MachineLearning.OptimisticOptimization.AssumptionsTests
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the number of near-optimal cells at a given depth

The dyadic partition of `[0, 1)` with `K = 2`, the semi-metric `|x - y|` and `δ(h) = 2^{-h-1}`, for
which the cells are well shaped with constant `ν = 1`: for every function `f`, and every `d` and
`C` that satisfy the `1`-near-optimality condition up to `δ(0) = 1/2`, the near-optimal cells of
depth `h` are at most `C δ(h)^{-d}`. For a constant function all `2^h` cells of depth `h` are
near-optimal, so that `2^h ≤ C δ(h)^{-d}`. The partition of a one-point type with `K = 1`, where
`d = 0` and `C = 1` satisfy the condition, has at most one near-optimal cell of each depth.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

open Set Cslib.MachineLearning.OptimisticOptimization
open CSLibExtTest.MachineLearning.OptimisticOptimization

/-! ## The dyadic partition of `[0, 1)` -/

theorem halfLength_pos (h : ℕ) : 0 < halfLength h := dyadic_boundsDiameters.1 h

theorem halfLength_le_halfLength_zero (h : ℕ) : halfLength h ≤ halfLength 0 :=
  antitone_nat_of_succ_le dyadic_boundsDiameters.2.1 (Nat.zero_le h)

/-- For every `f`, and every `d` and `C` that satisfy the `1`-near-optimality condition up to
`δ(0) = 1/2`, the near-optimal dyadic cells of depth `h` are at most `C δ(h)^{-d}`. -/
theorem card_dyadic_nearOptimalCells_le (f : Ico (0 : ℝ) 1 → ℝ) {d C : ℝ}
    (hcond : NearOptimalityCondition absDist f 1 (halfLength 0) d C) (h : ℕ) :
    ((Finset.univ.filter fun i : Fin (2 ^ h) ↦
        (⨆ y, f y) ≤ f (dyadic.center h i) + halfLength h).card : ℝ) ≤
      C * Real.rpow (halfLength h) (-d) :=
  dyadic.card_nearOptimalCells_le absDist f dyadic_wellShaped hcond (halfLength_pos h)
    (halfLength_le_halfLength_zero h)

/-- For a constant function, every cell is near-optimal, so the condition forces
`2^h ≤ C δ(h)^{-d}`. -/
example {d C : ℝ} (hcond : NearOptimalityCondition absDist (fun _ ↦ 0) 1 (halfLength 0) d C)
    (h : ℕ) : (2 : ℝ) ^ h ≤ C * Real.rpow (halfLength h) (-d) := by
  have := card_dyadic_nearOptimalCells_le (fun _ ↦ 0) hcond h
  rwa [Finset.filter_true_of_mem fun i _ ↦ by simp [(halfLength_pos h).le], Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this

/-! ## A one-point type -/

-- The one-point fixtures are public, for the tests of the loss bounds.
public section

/-- The partition of `Unit` with `K = 1`: every cell is the whole type. -/
def unitPartition : HierarchicalPartition Unit 1 where
  cell _ _ := univ
  center _ _ := ()
  center_mem _ _ := mem_univ _
  cell_zero _ := rfl
  pairwise_disjoint_children _ _ k k' hkk' := absurd (Subsingleton.elim k k') hkk'
  iUnion_children _ _ := iUnion_const _

/-- The only semi-metric on `Unit`. -/
def unitMetric : SemiMetric Unit where
  toFun _ _ := 0
  nonneg' _ _ := le_rfl
  symm' _ _ := rfl
  eq_zero_iff' _ _ := iff_of_true rfl (Subsingleton.elim _ _)

/-- On `Unit`, with `δ = 1`, the numbers `d = 0` and `C = 1` satisfy the `1`-near-optimality
condition up to `1` for every `f`, as a finite set of points of `Unit` has at most one element. -/
theorem unit_nearOptimalityCondition (f : Unit → ℝ) :
    NearOptimalityCondition unitMetric f 1 1 0 1 := by
  intro ε _ _ S _ _
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact_mod_cast S.card_le_univ

/-- The cells of `unitPartition` are well shaped for every `δ` and `ν`, as each is the whole
type. -/
theorem unit_wellShaped (δ : ℕ → ℝ) (ν : ℝ) : unitPartition.WellShaped unitMetric δ ν :=
  fun _ _ ↦ subset_univ _

end

/-- So the bound applies with `δ = 1`, `d = 0` and `C = 1`: each depth has at most
`1 * 1 ^ (-0) = 1` near-optimal cell. -/
example (f : Unit → ℝ) (h : ℕ) :
    ((Finset.univ.filter fun i : Fin (1 ^ h) ↦
        (⨆ y, f y) ≤ f (unitPartition.center h i) + 1).card : ℝ) ≤ 1 * Real.rpow 1 (-0) :=
  unitPartition.card_nearOptimalCells_le unitMetric f (unit_wellShaped (fun _ ↦ 1) 1)
    (unit_nearOptimalityCondition f) (h := h) one_pos le_rfl

end CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
