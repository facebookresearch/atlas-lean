/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity
public import Mathlib.Basic.Real.Basic
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for fractional knapsack by density

The main instance has items `(3, 5), (2, 3), (2, 3)` (weight, value) and capacity `4`. The
density order keeps the two equal-density items in index order, the greedy fill takes the first
item whole and half of the second, and its value is `13/2`, over `ℚ` by kernel evaluation and over
`ℝ` through the cast lemma. The optimality theorem then bounds every real fractional selection by
`13/2`, while the best zero-one value, computed by the verified dynamic program `solve`, is `6`.

Further cases: a capacity at which every item fits, a break item taken with a fraction other than
one half, capacity zero, the empty item list, ties in either listing order, and the discarding of
overweight items. Counterexamples show that the support condition of `fracGreedy_optimal`, the
positivity of weights, and the density order cannot be dropped.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensity

open Cslib.Algorithms.Lean.TimeM.Knapsack

/-- Items `(3, 5), (2, 3), (2, 3)`: densities `5/3`, `3/2`, `3/2`. -/
def items₄ : List Item := [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩]

theorem pos₄ : ∀ x ∈ items₄, 0 < x.weight := by decide

/-- The two items of density `3/2` keep their index order. -/
example : densityOrder items₄ 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
  decide +kernel

/-- The fill takes item `0` whole, half of item `1`, and nothing of item `2`. -/
example : fracGreedy items₄ ℚ 4 ⟨0, by decide⟩ = 1 ∧ fracGreedy items₄ ℚ 4 ⟨1, by decide⟩ = 1 / 2 ∧
    fracGreedy items₄ ℚ 4 ⟨2, by decide⟩ = 0 := by
  decide +kernel

/-- The greedy fractional value is `5 + 3/2 = 13/2`, and the fill uses the whole capacity. -/
theorem fracValue₄ : fracValue items₄ (fracGreedy items₄ ℚ 4) = 13 / 2 := by decide +kernel

example : fracWeight items₄ (fracGreedy items₄ ℚ 4) = 4 := by decide +kernel

/-- The same value over `ℝ`. -/
theorem fracValue₄_real : fracValue items₄ (fracGreedy items₄ ℝ 4) = 13 / 2 := by
  rw [fracValue_fracGreedy_ratCast, fracValue₄]
  norm_num

/-- Every real fractional selection for capacity `4` has value at most `13/2` (no item weighs
more than `4`). -/
example (y : Fin items₄.length → ℝ) (hy : FracFeasible items₄ 4 y) : fracValue items₄ y ≤ 13 / 2 :=
  fracValue₄_real ▸ fracGreedy_optimal_of_forall_le items₄ pos₄ 4 (by decide) y hy

/-- The greedy vector is a real fractional selection. -/
example : FracFeasible items₄ 4 (fracGreedy items₄ ℝ 4) := fracGreedy_feasible items₄ 4

/-- The best zero-one value is `6`, attained by items `1` and `2`. -/
example : (solve items₄ 4).ret.value = 6 ∧
    (solve items₄ 4).ret.chosen = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  decide

/-- The zero-one optimum is bounded by the fractional optimum, strictly here. -/
example : ((solve items₄ 4).ret.value : ℚ) ≤ fracValue items₄ (fracGreedy items₄ ℚ 4) := by
  obtain ⟨hfeas, hval, -⟩ := solve_correct items₄ 4
  rw [hval]
  exact totalValue_le_fracValue_fracGreedy items₄ pos₄ 4 hfeas

example : ((6 : ℕ) : ℚ) < fracValue items₄ (fracGreedy items₄ ℚ 4) := by
  rw [fracValue₄]
  norm_num

/-- The selection vector of `{1, 2}` is a fractional selection of value `6`. -/
example : FracFeasible items₄ 4 (selectionVector items₄ ℚ {⟨1, by decide⟩, ⟨2, by decide⟩}) ∧
    fracValue items₄ (selectionVector items₄ ℚ {⟨1, by decide⟩, ⟨2, by decide⟩}) = 6 :=
  ⟨fracFeasible_selectionVector items₄ (by unfold Feasible; decide), by
    rw [fracValue_selectionVector]
    decide⟩

/-- Capacity `7`: every item fits and the fill takes all of them. -/
example : fracValue items₄ (fracGreedy items₄ ℚ 7) = 11 ∧
    ∀ j, fracGreedy items₄ ℚ 7 j = 1 := by
  decide +kernel

/-- Capacity `6`: items `0` and `1` fit, then half of item `2`, so the value is `19/2`. -/
example : fracGreedy items₄ ℚ 6 ⟨2, by decide⟩ = 1 / 2 ∧
    fracValue items₄ (fracGreedy items₄ ℚ 6) = 19 / 2 := by
  decide +kernel

/-- Capacity `3`: item `0` exactly fits and nothing else is taken. -/
example : fracValue items₄ (fracGreedy items₄ ℚ 3) = 5 ∧
    fracGreedy items₄ ℚ 3 ⟨1, by decide⟩ = 0 := by
  decide +kernel

/-- Capacity `1`: every item weighs more than `1`, so all are discarded. -/
example : densityOrder items₄ 1 = [] ∧ fracValue items₄ (fracGreedy items₄ ℚ 1) = 0 := by
  decide +kernel

/-- Capacity `2`: only items `1` and `2` are retained; item `1` fills the knapsack. -/
example : densityOrder items₄ 2 = [⟨1, by decide⟩, ⟨2, by decide⟩] ∧
    fracValue items₄ (fracGreedy items₄ ℚ 2) = 3 := by
  decide +kernel

/-- Capacity `0`: every positive-weight item is discarded and the value is `0`. -/
example : densityOrder items₄ 0 = [] ∧ fracValue items₄ (fracGreedy items₄ ℚ 0) = 0 := by
  decide +kernel

/-- The empty item list. -/
example : fracValue ([] : List Item) (fracGreedy [] ℚ 5) = 0 := by decide +kernel

/-- The first two items have equal density `2`, so the heavier one stays first by input order.
At capacity `4` both fit whole, leaving room for one quarter of item `2` (density `1/4`). -/
def ties : List Item := [⟨2, 4⟩, ⟨1, 2⟩, ⟨4, 1⟩]

example : densityOrder ties 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
    fracGreedy ties ℚ 2 ⟨0, by decide⟩ = 1 ∧ fracGreedy ties ℚ 2 ⟨1, by decide⟩ = 0 ∧
    fracValue ties (fracGreedy ties ℚ 4) = 25 / 4 := by
  decide +kernel

/-- The same densities listed lighter first: the order is again by index. -/
def tiesRev : List Item := [⟨1, 2⟩, ⟨2, 4⟩]

example : densityOrder tiesRev 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    fracGreedy tiesRev ℚ 2 ⟨1, by decide⟩ = 1 / 2 ∧
    fracValue tiesRev (fracGreedy tiesRev ℚ 2) = 4 := by
  decide +kernel

/-- Index order and density order differ: item `1` has the higher density and is filled first. -/
example : densityOrder [⟨1, 1⟩, ⟨1, 2⟩] 1 = [⟨1, by decide⟩, ⟨0, by decide⟩] ∧
    fracValue [⟨1, 1⟩, ⟨1, 2⟩] (fracGreedy [⟨1, 1⟩, ⟨1, 2⟩] ℚ 1) = 2 := by
  decide +kernel

/-- Nothing after the fractional item is taken, not even an item of weight zero (here a
zero-value one, which keeps its index position in the order). -/
example : densityOrder [⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩] 2 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
    fracGreedy [⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩] ℚ 2 ⟨1, by decide⟩ = 1 / 2 ∧
    fracGreedy [⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 0⟩] ℚ 2 ⟨2, by decide⟩ = 0 := by
  decide +kernel

/-- An item heavier than the capacity is discarded even though it has the highest density. -/
def heavy : List Item := [⟨5, 100⟩, ⟨1, 1⟩]

example : densityOrder heavy 4 = [⟨1, by decide⟩] ∧
    fracValue heavy (fracGreedy heavy ℚ 4) = 1 := by
  decide +kernel

/-- **The support condition cannot be dropped.** Taking `4/5` of the discarded item is a
fractional selection of value `80`, above the greedy value `1`. -/
example : FracFeasible heavy 4 (fun j => if j = ⟨0, by decide⟩ then (4 / 5 : ℚ) else 0) ∧
    fracValue heavy (fun j => if j = ⟨0, by decide⟩ then (4 / 5 : ℚ) else 0) = 80 ∧
    fracValue heavy (fracGreedy heavy ℚ 4) < 80 := by
  decide +kernel

/-- A zero-weight, zero-value item compares as density-equal to every item. -/
def zeroItem : List Item := [⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 2⟩]

/-- **Positive weights cannot be dropped.** The density comparison is not transitive here, the
sort leaves the low-density item first, and the greedy value `1` is below the value `2` of the
feasible set `{2}`. -/
example : DensityGE zeroItem ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    DensityGE zeroItem ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
    ¬ DensityGE zeroItem ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    densityOrder zeroItem 1 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
    fracValue zeroItem (fracGreedy zeroItem ℚ 1) = 1 ∧
    FracFeasible zeroItem 1 (selectionVector zeroItem ℚ {⟨2, by decide⟩}) ∧
    fracValue zeroItem (selectionVector zeroItem ℚ {⟨2, by decide⟩}) = 2 := by
  decide +kernel

/-- **The density order cannot be dropped.** Filling in the order `1, 2, 0` gives `6`, below the
fractional optimum `13/2`. -/
example : fracValue items₄
    (fracFill items₄ ℚ [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] 4) = 6 := by
  decide +kernel

/-- `fracFill_optimal` applies to every sorted order, here one that omits item `0`: the fill of
`[1, 2]` is optimal among the selections that are zero on item `0`. -/
example (y : Fin items₄.length → ℚ) (hy : FracFeasible items₄ 4 y) (h0 : y ⟨0, by decide⟩ = 0) :
    fracValue items₄ y ≤ 6 := by
  have h := fracFill_optimal items₄ [⟨1, by decide⟩, ⟨2, by decide⟩] (by decide) (by decide) 4 y
    hy fun j hj => by
      have : j = ⟨0, by decide⟩ := by revert hj; revert j; decide
      rw [this, h0]
  have hv : fracValue items₄ (fracFill items₄ ℚ [⟨1, by decide⟩, ⟨2, by decide⟩] 4) = 6 := by
    decide +kernel
  exact hv ▸ h

end CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensity
