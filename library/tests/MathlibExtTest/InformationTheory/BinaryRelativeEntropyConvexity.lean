/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropyConvexity
public import Mathlib.Tactic.NormNum

/-!
# Tests for convexity of the binary relative entropy

Covers convexity in both arguments (interior midpoint, endpoint weights `t = 0` and `t = 1`,
infinite endpoint `0 * ∞ = 0` convention), nonnegativity, zero characterization, and unique
minimizers in both slices.
-/

noncomputable section

open scoped ENNReal unitInterval
open _root_.InformationTheory

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyConvexity

private abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private abbrev quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private abbrev threeQuarter : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

private lemma half_ne_quarter : half ≠ quarter :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 1 / 4) (congrArg Subtype.val h)

private lemma quarter_ne_zero : quarter ≠ 0 :=
  fun h => (by norm_num : (1 / 4 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma quarter_ne_one : quarter ≠ 1 :=
  fun h => (by norm_num : (1 / 4 : ℝ) ≠ 1) (congrArg Subtype.val h)

/-- First-argument convexity at the midpoint of `1/4` and `3/4` against reference `1/4`. -/
example :
    binaryRelativeEntropy (Set.Icc.convexComb quarter threeQuarter half) quarter ≤
      ((unitInterval.toNNReal (unitInterval.symm half) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter quarter +
      ((unitInterval.toNNReal half : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy threeQuarter quarter :=
  binaryRelativeEntropy_convex.1 quarter threeQuarter quarter half

/-- Second-argument convexity in the finite branch (`x = 1/4`, `y = 3/4`, `p = 1/4`, `t = 1/2`):
both reference probabilities lie strictly in `(0, 1)` and the right-hand side is finite. -/
example :
    let rhs :=
      ((unitInterval.toNNReal (unitInterval.symm half) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter quarter +
      ((unitInterval.toNNReal half : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter threeQuarter
    binaryRelativeEntropy quarter (Set.Icc.convexComb quarter threeQuarter half) ≤ rhs ∧
      rhs ≠ ⊤ := by
  intro rhs
  refine ⟨binaryRelativeEntropy_convex.2.1 quarter quarter threeQuarter half, ?_⟩
  have h1 : binaryRelativeEntropy quarter quarter = 0 :=
    (binaryRelativeEntropy_convex.2.2.2.1 quarter quarter).mpr rfl
  have h2 : binaryRelativeEntropy quarter threeQuarter =
      (((1 / 4 : ℝ) * Real.log (1 / 3) + (3 / 4 : ℝ) * Real.log 3 : ℝ) : EReal) := by
    have hsp := (binaryRelativeEntropy_spec quarter threeQuarter).2.2.2.1
      (by norm_num [quarter]) (by norm_num [quarter])
      (by norm_num [threeQuarter]) (by norm_num [threeQuarter])
    rw [hsp]
    norm_num [quarter, threeQuarter]
  have hh : ((unitInterval.toNNReal half : ℝ≥0∞) : EReal) = ((1 / 2 : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
      max_eq_left (NNReal.coe_nonneg _), unitInterval.coe_toNNReal]
  simp only [rhs, h1, h2, hh, mul_zero, zero_add, ← EReal.coe_mul]
  exact EReal.coe_ne_top _

/-- Second-argument convexity with an infinite endpoint (`x = 0`, `y = 1/2`, `p = 1/4`,
`t = 1/2`): the left-hand side is finite (`d(1/4, 1/4) = 0`) and the right-hand side is `⊤`. -/
example :
    binaryRelativeEntropy quarter (Set.Icc.convexComb 0 half half) ≤
      ((unitInterval.toNNReal (unitInterval.symm half) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter 0 +
      ((unitInterval.toNNReal half : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter half :=
  binaryRelativeEntropy_convex.2.1 quarter 0 half half

/-- Endpoint weight `t = 0` with `y = 0`: the `0 * ∞ = 0` term disappears, giving the finite
simplification `d(1/4, 1/2)`. -/
example :
    ((unitInterval.toNNReal (unitInterval.symm 0) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter half +
      ((unitInterval.toNNReal 0 : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter 0 = binaryRelativeEntropy quarter half ∧
    binaryRelativeEntropy quarter (Set.Icc.convexComb half 0 0) ≤
      binaryRelativeEntropy quarter half := by
  have hsimp :
      ((unitInterval.toNNReal (unitInterval.symm 0) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy quarter half +
        ((unitInterval.toNNReal 0 : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy quarter 0 = binaryRelativeEntropy quarter half := by
    simp
  have hineq := binaryRelativeEntropy_convex.2.1 quarter half 0 0
  rw [hsimp] at hineq
  exact ⟨hsimp, hineq⟩

/-- Endpoint weight `t = 1` with `x = 0`: the `0 * ∞ = 0` term disappears, giving the finite
simplification `d(1/4, 1/2)`. -/
example :
    ((unitInterval.toNNReal (unitInterval.symm 1) : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter 0 +
      ((unitInterval.toNNReal 1 : ℝ≥0∞) : EReal) *
        binaryRelativeEntropy quarter half = binaryRelativeEntropy quarter half ∧
    binaryRelativeEntropy quarter (Set.Icc.convexComb 0 half 1) ≤
      binaryRelativeEntropy quarter half := by
  have hsimp :
      ((unitInterval.toNNReal (unitInterval.symm 1) : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy quarter 0 +
        ((unitInterval.toNNReal 1 : ℝ≥0∞) : EReal) *
          binaryRelativeEntropy quarter half = binaryRelativeEntropy quarter half := by
    simp
  have hineq := binaryRelativeEntropy_convex.2.1 quarter 0 half 1
  rw [hsimp] at hineq
  exact ⟨hsimp, hineq⟩

/-- Strict positivity off the diagonal and zero on the diagonal. -/
example :
    binaryRelativeEntropy quarter quarter = 0 ∧
      0 ≤ binaryRelativeEntropy half quarter ∧
      binaryRelativeEntropy half quarter ≠ 0 := by
  have hc := binaryRelativeEntropy_convex
  refine ⟨(hc.2.2.2.1 quarter quarter).mpr rfl, hc.2.2.1 half quarter, ?_⟩
  intro h
  exact half_ne_quarter ((hc.2.2.2.1 half quarter).mp h)

/-- Unique minimizers in both slices. -/
example :
    (∀ p : unitInterval,
      binaryRelativeEntropy quarter quarter ≤ binaryRelativeEntropy p quarter ∧
        (binaryRelativeEntropy p quarter = binaryRelativeEntropy quarter quarter →
          p = quarter)) ∧
    (∀ q : unitInterval,
      binaryRelativeEntropy quarter quarter ≤ binaryRelativeEntropy quarter q ∧
        (binaryRelativeEntropy quarter q = binaryRelativeEntropy quarter quarter →
          q = quarter)) :=
  ⟨binaryRelativeEntropy_convex.2.2.2.2.1 quarter,
    binaryRelativeEntropy_convex.2.2.2.2.2 quarter⟩

/-- At the mismatched endpoint `p = 1/4, q = 0`, `d(p, q) = ⊤ ≠ 0`. -/
example : binaryRelativeEntropy quarter 0 = ⊤ ∧ binaryRelativeEntropy quarter 0 ≠ 0 := by
  have htop := (binaryRelativeEntropy_spec quarter 0).2.2.2.2.2.2.1
  rw [htop, ite_eq_right quarter_ne_zero]
  exact ⟨rfl, EReal.top_ne_zero⟩

/-- At the mismatched endpoint `p = 1/4, q = 1`, `d(p, q) = ⊤ ≠ 0`. -/
example : binaryRelativeEntropy quarter 1 = ⊤ ∧ binaryRelativeEntropy quarter 1 ≠ 0 := by
  have htop := (binaryRelativeEntropy_spec quarter 1).2.2.2.2.2.2.2.1
  rw [htop, ite_eq_right quarter_ne_one]
  exact ⟨rfl, EReal.top_ne_zero⟩

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyConvexity
