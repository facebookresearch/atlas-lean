/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.SmoothedComplexity

/-!
# Tests for Gaussian-smoothed costs

The tests check zero noise at a concrete boundary input, constant costs (including infinity),
dimension zero, and the finite bounds for a nonconstant Lipschitz cost at a nonzero scale.
-/

open Cslib.Algorithms.Lean.SmoothedComplexity MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- At zero noise the supremum includes the sphere, not just the open unit ball: this cost
vanishes in the interior and is `1` on and outside the sphere. -/
example : gaussianSmoothedCost
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ if ‖x‖ < 1 then 0 else 1) 0 = 1 := by
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by simp [x, EuclideanSpace.single]
  let u : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨x, by simp [Metric.mem_closedBall, hx]⟩
  rw [gaussianSmoothedCost_zero, worstCaseCost]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · split <;> simp
  · simpa [u, hx] using
      (le_iSup (fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        if ‖(y : EuclideanSpace ℝ (Fin 1))‖ < 1 then (0 : ℝ≥0∞) else 1) u)

/-- A finite constant cost is unchanged by nonzero noise. -/
example : gaussianSmoothedCost (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 7) 2 = 7 := by
  simp

/-- The extended expectation retains an infinite cost rather than returning zero. -/
example : gaussianSmoothedCost (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ∞) 2 = ∞ := by
  simp

/-- There is no perturbation even at positive scale in dimension zero. -/
example (c : EuclideanSpace ℝ (Fin 0) → ℝ≥0∞) : gaussianSmoothedCost c 3 = c 0 := by
  simp

/-- For the norm cost at scale `1`, both suprema are finite and their difference in either
direction is bounded by the first Gaussian norm moment. -/
example :
    let c := fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal ‖x‖
    let ε := ENNReal.ofReal (∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))))
    worstCaseCost c < ∞ ∧ gaussianSmoothedCost c 1 < ∞ ∧
      gaussianSmoothedCost c 1 ≤ worstCaseCost c + ε ∧
      worstCaseCost c ≤ gaussianSmoothedCost c 1 + ε := by
  simpa using gaussianSmoothedCost_bounds
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : EuclideanSpace ℝ (Fin 2) → ℝ))
    (fun _ ↦ norm_nonneg _) 1

/-- The norm cost at the origin scales by `|σ|`: positive noise is actually added, even
when the adversarial input is zero. -/
example (σ : ℝ) :
    gaussianExpectedCost (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal ‖y‖) σ 0 =
      ENNReal.ofReal (|σ| * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 1)))) := by
  rw [gaussianExpectedCost_eq_ofReal_integral lipschitzWith_one_norm (fun _ ↦ norm_nonneg _)]
  simp only [zero_add, norm_smul, Real.norm_eq_abs, integral_const_mul]

/-- One polynomial works across all dimensions, including dimension zero. -/
example : HasPolynomialSmoothedComplexity (I := Fin) (fun n _ ↦ (n : ℝ≥0∞) ^ 2) := by
  refine ⟨fun _ ↦ measurable_const, MvPolynomial.X 0 ^ 2, ?_⟩
  intro n σ _
  simp

/-- A divergent smoothed expectation cannot be bounded by a finite polynomial. -/
example : ¬ HasPolynomialSmoothedComplexity (I := Fin) (fun _ _ ↦ ∞) := by
  rintro ⟨_, p, hp⟩
  simpa using hp 1 1 zero_lt_one

/-- At negative scale, the uniform bound uses the magnitude of the scale. The center is
arbitrary, so this pointwise result does not require membership in the unit ball. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    |(gaussianExpectedCost (fun y ↦ ENNReal.ofReal ‖y‖) (-1) x).toReal - ‖x‖| ≤
      ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  simpa using abs_gaussianExpectedCost_sub_le
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : EuclideanSpace ℝ (Fin 2) → ℝ))
    (fun _ ↦ norm_nonneg _) (-1) x
