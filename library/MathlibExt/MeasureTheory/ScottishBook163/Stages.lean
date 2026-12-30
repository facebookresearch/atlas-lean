/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Coordinates
public import MathlibExt.MeasureTheory.ScottishBook163.Covers
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Talagrand's finite stages and their limiting submeasure

At truncation `p`, stage `p` consists of the base marks. For `k < p`, stage `k` contains the
next stage and the level-`k` marks thin for its cost. A mark belongs to the limiting layer `k`
when it belongs to the new layer at almost every truncation in the level ultrafilter. The
limiting cost is the finite-cover cost of the base marks and all limiting layers from `k` on.

## References

* [M. Talagrand, *Maharam's problem*
  (§3, (3.3)–(3.8); §§4–5, (4.1) and (5.2))][talagrand2006maharam]
-/

@[expose] public section

open Filter
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Exponent governing the loss when a marked index set is shortened. -/
noncomputable def exponent (k : ℕ) : ℝ := ((k + 5 : ℝ) ^ 3)⁻¹

/-- Coordinate budget for the level `k` avoidance sets. -/
def baseBudget (k : ℕ) : ℕ := 2 ^ (k + 6) * (2 ^ (k + 5)) ^ ((k + 5) ^ 3)

/-- Coordinate budget for the thin marks, including the earlier avoidance coordinates. -/
def thinBudget (k : ℕ) : ℕ := 2 ^ (2 * k + 10 + (k + 5) ^ 4) * (8 + baseBudget (k - 1))

/-- Cost assigned to a nonempty collection of `s` marked coordinates with budget `N`. -/
noncomputable def price (k N s : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ k * ((N : ℝ≥0) / s) ^ exponent k

/-- Full-size marks have exactly the dyadic price. -/
theorem price_full (k N : ℕ) (hN : 0 < N) : price k N N = (1 / 2 : ℝ≥0) ^ k := by
  simp [price, hN.ne']

/-- The base family `D`, ranging over all positive levels. Empty mark sets are excluded so the
cardinality in the denominator of the weight is positive. -/
def baseFamily : Set (Mark Event) := {x | ∃ k > 0, x.indices.Nonempty ∧ 0 ∉ x.indices ∧
  x.indices.card ≤ baseBudget k ∧ x.weight = price k (baseBudget k) x.indices.card ∧
  ∃ z : Point, x.carrier = avoid x.indices z}

/-- The new family admitted at level `k` when holes are measured by `ν`. -/
def thinFamily (k : ℕ) (ν : Event → ℝ≥0∞) : Set (Mark Event) := {x |
  x.indices.Nonempty ∧ 0 ∉ x.indices ∧ x.indices.card ≤ thinBudget k ∧
  x.weight = price k (thinBudget k) x.indices.card ∧ Thin ν x.indices x.carrier}

/-- The finite family of levels starting at `k`, with `d` recursive steps before the base case. -/
noncomputable def stages (k : ℕ) : ℕ → Set (Mark Event)
  | 0 => baseFamily
  | d + 1 => let C := stages (k + 1) d; C ∪ thinFamily k (coverCost C)

/-- The class `C_{k,p}`. For `p < k` we use the same base case as for `p = k`. -/
noncomputable def stage (k p : ℕ) : Set (Mark Event) := stages k (p - k)

/-- The class `E_{k,p}` of new marks at a finite stage. -/
noncomputable def newMarks (k p : ℕ) : Set (Mark Event) :=
  if k < p then thinFamily k (coverCost (stage (k + 1) p)) else baseFamily

/-- The truncation at level `p` always includes the next level; when `k < p` it also includes
all newly admitted thin marks. -/
theorem stage_eq_union (k p : ℕ) : stage k p = stage (k + 1) p ∪ newMarks k p := by
  by_cases h : k < p
  · rw [stage, show p - k = (p - (k + 1)) + 1 by omega, stages, newMarks, ite_eq_left h]
    rfl
  · simp [stage, newMarks, h, Nat.sub_eq_zero_of_le (show p ≤ k from Nat.le_of_not_gt h),
      Nat.sub_eq_zero_of_le (show p ≤ k + 1 by omega), stages]

/-- Membership of a mark is preserved when a smaller starting level is used. -/
theorem stage_antitone (p : ℕ) : Antitone (fun k ↦ stage k p) :=
  antitone_nat_of_succ_le fun k _ hx ↦ (stage_eq_union k p) ▸ Or.inl hx

/-- Every finite stage contains the base family. -/
theorem base_subset_stage (k p : ℕ) : baseFamily ⊆ stage k p := by
  have h : stage (max k p) p = baseFamily := by simp [stage, stages]
  exact h ▸ stage_antitone p (le_max_left k p)

/-- A nonprincipal ultrafilter on the truncation levels. -/
noncomputable def levels : Ultrafilter ℕ := Ultrafilter.of atTop

/-- A mark belongs to a limiting thin layer when it is admitted at almost every truncation. -/
def limitLayer (k : ℕ) : Set (Mark Event) := {x | ∀ᶠ p in levels.toFilter, x ∈ newMarks k p}

/-- Base marks and all limiting thin layers at or above `k`. -/
def limitFamily (k : ℕ) : Set (Mark Event) := baseFamily ∪ ⋃ r ≥ k, limitLayer r

/-- The submeasure `ν_k`; Talagrand's example is the level-one function. -/
noncomputable def limitCost (k : ℕ) : Event → ℝ≥0∞ := coverCost (limitFamily k)

end MathlibExt.MeasureTheory.Talagrand
