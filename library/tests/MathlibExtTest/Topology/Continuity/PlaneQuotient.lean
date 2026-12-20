/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuity
import MathlibExt.Topology.Continuity.PlaneQuotient

/-! # The plane quotient on axes, diagonals and punctured balls -/

open Set Real Metric

namespace PlaneQuotientTest

example : productOverSumSquares (0, 0) = 0 ∧ productOverSumSquares (2, -2) = -(1 / 2) := by
  norm_num [productOverSumSquares]

example : ContinuousAt (fun y : ℝ ↦ productOverSumSquares (0, y)) 0 ∧
    ContinuousAt (fun x : ℝ ↦ productOverSumSquares (x, 3)) (-1) :=
  ⟨(continuous_productOverSumSquares_sections.1 0).continuousAt,
    (continuous_productOverSumSquares_sections.2 3).continuousAt⟩

-- An interior value and both endpoints occur even when the origin is excluded.
example : ∀ c ∈ ({-(1 / 2), 1 / 7, 1 / 2} : Set ℝ),
    ∃ p ∈ ball ((0, 0) : ℝ × ℝ) (1 / 100), p ≠ (0, 0) ∧ productOverSumSquares p = c := by
  intro c hc
  have him : c ∈ productOverSumSquares '' (ball (0, 0) (1 / 100) \ {(0, 0)}) := by
    rw [image_productOverSumSquares_punctured_ball _ (by norm_num)]
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num
  obtain ⟨p, hp, he⟩ := him
  exact ⟨p, hp.1, hp.2, he⟩

-- The opposite inclusion rules out every larger output.
example (p : ℝ × ℝ) (hp : p ∈ ball (0, 0) 2 \ {(0, 0)}) : productOverSumSquares p ≠ 3 := by
  have hi := mem_image_of_mem productOverSumSquares hp
  rw [image_productOverSumSquares_punctured_ball _ (by norm_num)] at hi
  intro h
  rw [h] at hi
  norm_num [mem_Icc] at hi

-- Noncontinuity is posed as an exercise in Jiří Lebl, Basic Analysis I, v6.3, §7.5,
-- Exercise 7.5.2(b), p. 293, https://www.jirka.org/ra/.
open MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuityWanted in
example : ¬ Continuous Real.productOverSumSquares := fun hc ↦
  (continuousOn_compl_and_not_continuousAt_mul_div_sq_add_sq Real.productOverSumSquares
    ⟨fun _ _ ↦ rfl, by norm_num [Real.productOverSumSquares]⟩).2 hc.continuousAt

end PlaneQuotientTest
