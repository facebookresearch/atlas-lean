/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.Dissimilarity
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith

/-!
# Tests for dissimilarities

The dissimilarity `ℓ(x, y) = max (y - x) 0` on `ℝ`, which is not symmetric and vanishes at a pair
of distinct points, and its ball of radius `1` centered at `0`, which holds `-5` but not `1`. The
dissimilarity `|x - y|` on `ℝ`: the diameter of `[0, 1]` is `1`, and that of `ℝ` is `∞`. The zero
dissimilarity, whose balls of radius `1` are the whole type. The diameter of the empty set and of a
singleton, the center of a ball of radius `1 / 2`, and the empty ball of radius `0`.
-/

open scoped ENNReal

namespace DissimilarityTests

/-! ## A dissimilarity that is not symmetric -/

/-- The dissimilarity `ℓ(x, y) = max (y - x) 0` on `ℝ`, the positive part of `y - x`. -/
noncomputable def posPart : Dissimilarity ℝ where
  toFun x y := max (y - x) 0
  nonneg' _ _ := le_max_right _ _
  apply_self' x := by simp

theorem posPart_apply (x y : ℝ) : posPart x y = max (y - x) 0 := Dissimilarity.mk_apply _ _ _ x y

/-- `ℓ(0, 1) = 1` but `ℓ(1, 0) = 0`: the dissimilarity is not symmetric, and it vanishes at a
pair of distinct points. -/
example : posPart 0 1 = 1 ∧ posPart 1 0 = 0 := by
  simp only [posPart_apply]
  norm_num

/-- The ball of radius `1` centered at `0` holds `-5`, but not `1`. -/
example : (-5 : ℝ) ∈ posPart.ball 0 1 ∧ (1 : ℝ) ∉ posPart.ball 0 1 := by
  simp only [Dissimilarity.mem_ball, posPart_apply]
  norm_num

/-! ## The dissimilarity `|x - y|` and diameters -/

/-- The dissimilarity `ℓ(x, y) = |x - y|` on `ℝ`. -/
noncomputable def absDiff : Dissimilarity ℝ where
  toFun x y := |x - y|
  nonneg' _ _ := abs_nonneg _
  apply_self' x := by simp

theorem absDiff_apply (x y : ℝ) : absDiff x y = |x - y| := Dissimilarity.mk_apply _ _ _ x y

/-- The diameter of `[0, 1]` for `|x - y|` is `1`. -/
example : absDiff.ediam (Set.Icc 0 1) = 1 := by
  refine le_antisymm (absDiff.ediam_le_iff.2 fun x hx y hy ↦ ?_) ?_
  · rw [absDiff_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have := absDiff.ofReal_le_ediam_of_mem (A := Set.Icc 0 1) (x := 0) (y := 1) (by norm_num)
      (by norm_num)
    simpa [absDiff_apply] using this

/-- The diameter of `ℝ` for `|x - y|` is `∞`. -/
example : absDiff.ediam Set.univ = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have := absDiff.ofReal_le_ediam_of_mem (A := Set.univ) (x := 0) (y := r) trivial trivial
  simpa [absDiff_apply] using this

/-- The empty set and a singleton have diameter `0`. -/
example (x : ℝ) : absDiff.ediam ∅ = 0 ∧ absDiff.ediam {x} = 0 :=
  ⟨absDiff.ediam_empty, absDiff.ediam_singleton x⟩

/-! ## The zero dissimilarity and balls -/

/-- The zero dissimilarity: `ℓ(x, y) = 0` for all `x, y`. -/
def zero (X : Type*) : Dissimilarity X where
  toFun _ _ := 0
  nonneg' _ _ := le_rfl
  apply_self' _ := rfl

/-- Every ball of radius `1` of the zero dissimilarity is the whole type. -/
example {X : Type*} (x : X) : (zero X).ball x 1 = Set.univ := by
  ext y
  simp [zero]

/-- A ball of radius `1 / 2` contains its center. -/
example {X : Type*} (ℓ : Dissimilarity X) (x : X) : x ∈ ℓ.ball x (1 / 2) :=
  ℓ.mem_ball_self (by norm_num)

/-- A ball of radius `0` is empty, even at its center. -/
example {X : Type*} (ℓ : Dissimilarity X) (x : X) : ℓ.ball x 0 = ∅ ∧ x ∉ ℓ.ball x 0 :=
  ⟨ℓ.ball_eq_empty.2 le_rfl, by simp⟩

end DissimilarityTests
