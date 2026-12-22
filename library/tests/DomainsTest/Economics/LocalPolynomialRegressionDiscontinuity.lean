/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LocalPolynomialRegressionDiscontinuity

/-!
# Tests for local polynomial estimators at a regression-discontinuity cutoff

Six data points lie three on each side of the cutoff: the outcome is $0$ on the left and
$1 + 2x$ on the right. With the uniform kernel, $k = 1$ on $[0, 4]$, and bandwidth $1$, every point
has weight $1$ on its side. The local-linear and local-quadratic fits on both sides have unique
minimizers and recover the two lines. So the sharp RD estimate is $1$, the jump of the
intercepts, the local-linear estimate of the jump of the slope is $2$, and, since the
local-quadratic fits have no $x^2$ term, the bias-corrected sharp RD estimate is $1$ as well. The
Gram matrices of the local-linear fits are invertible, and the bias constant of the right
local-linear fit for $x^2$ is $-10/3$.
-/

namespace DomainsTest.Economics.LocalPolynomialRegressionDiscontinuity

open WantedExt.Economics.LocalPolynomialRegressionDiscontinuityWanted Set
open MathlibExt.Probability.Statistics.GLM.IRLS (wrss weightedGram)

-- The running variable: three points on each side of the cutoff.
def xs : Fin 6 → ℝ := ![-3, -2, -1, 1, 2, 3]

-- The outcome: `0` on the left and `1 + 2x` on the right.
def ys : Fin 6 → ℝ := ![0, 0, 0, 3, 5, 7]

-- The uniform kernel on `[0, 4]`.
def unif : ℝ → ℝ := fun _ => 1

theorem unif_nonneg : ∀ u ∈ Icc (0 : ℝ) 4, 0 ≤ unif u := fun _ _ => zero_le_one

theorem unif_bddAbove : BddAbove (unif '' Icc (0 : ℝ) 4) :=
  ⟨1, by rintro _ ⟨u, -, rfl⟩; exact le_rfl⟩

-- A nonnegative function with a single zero has a unique minimizer, its zero.
theorem existsUnique_isMinOn {ι : Type*} {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) {x₀ : ι}
    (h₀ : f x₀ = 0) (huniq : ∀ x, f x = 0 → x = x₀) : ∃! x, IsMinOn f univ x := by
  refine ⟨x₀, isMinOn_iff.2 fun x _ => h₀ ▸ hf x, fun x hx => huniq x ?_⟩
  exact le_antisymm (h₀ ▸ isMinOn_iff.1 hx x₀ (mem_univ x₀)) (hf x)

-- The local-linear objectives on the two sides.
theorem objective_right_one (β : Fin 2 → ℝ) :
    objective 6 xs ys (kernel 4 unif) true 1 1 β =
      (3 - (β 0 + β 1)) ^ 2 + (5 - (β 0 + 2 * β 1)) ^ 2 + (7 - (β 0 + 3 * β 1)) ^ 2 := by
  simp [objective, wrss, Matrix.mulVec, sideWeight, bandwidthKernel, kernel, unif, regressor,
    dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, xs, ys, indicator]
  norm_num

theorem objective_left_one (β : Fin 2 → ℝ) :
    objective 6 xs ys (kernel 4 unif) false 1 1 β =
      (β 0 - 3 * β 1) ^ 2 + (β 0 - 2 * β 1) ^ 2 + (β 0 - β 1) ^ 2 := by
  simp [objective, wrss, Matrix.mulVec, sideWeight, bandwidthKernel, kernel, unif, regressor,
    dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, xs, ys, indicator]
  norm_num
  ring

-- The local-quadratic objectives on the two sides.
theorem objective_right_two (β : Fin 3 → ℝ) :
    objective 6 xs ys (kernel 4 unif) true 2 1 β =
      (3 - (β 0 + β 1 + β 2)) ^ 2 + (5 - (β 0 + 2 * β 1 + 4 * β 2)) ^ 2 +
        (7 - (β 0 + 3 * β 1 + 9 * β 2)) ^ 2 := by
  simp [objective, wrss, Matrix.mulVec, sideWeight, bandwidthKernel, kernel, unif, regressor,
    dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, xs, ys, indicator]
  norm_num

theorem objective_left_two (β : Fin 3 → ℝ) :
    objective 6 xs ys (kernel 4 unif) false 2 1 β =
      (β 0 - 3 * β 1 + 9 * β 2) ^ 2 + (β 0 - 2 * β 1 + 4 * β 2) ^ 2 +
        (β 0 - β 1 + β 2) ^ 2 := by
  simp [objective, wrss, Matrix.mulVec, sideWeight, bandwidthKernel, kernel, unif, regressor,
    dotProduct, Fin.sum_univ_six, Fin.sum_univ_three, xs, ys, indicator]
  norm_num
  ring

-- The coefficients of the two lines.
def lineRight : Fin 2 → ℝ := ![1, 2]

def lineLeft : Fin 2 → ℝ := ![0, 0]

def quadRight : Fin 3 → ℝ := ![1, 2, 0]

def quadLeft : Fin 3 → ℝ := ![0, 0, 0]

theorem fitAvailable_one : ∀ right, FitAvailable 6 xs ys (kernel 4 unif) right 1 1 := by
  intro right
  refine ⟨one_pos, ?_⟩
  cases right
  · refine existsUnique_isMinOn (x₀ := lineLeft) (fun β => by rw [objective_left_one]; positivity)
      (by rw [objective_left_one]; simp [lineLeft]) fun β hβ => ?_
    rw [objective_left_one] at hβ
    have h1 : β 0 - 3 * β 1 = 0 := by nlinarith [sq_nonneg (β 0 - 2 * β 1), sq_nonneg (β 0 - β 1)]
    have h2 : β 0 - β 1 = 0 := by nlinarith [sq_nonneg (β 0 - 2 * β 1), sq_nonneg (β 0 - 3 * β 1)]
    ext i
    fin_cases i <;> simp [lineLeft] <;> linarith
  · refine existsUnique_isMinOn (x₀ := lineRight)
      (fun β => by rw [objective_right_one]; positivity)
      (by rw [objective_right_one]; norm_num [lineRight]) fun β hβ => ?_
    rw [objective_right_one] at hβ
    have h1 : 3 - (β 0 + β 1) = 0 := by
      nlinarith [sq_nonneg (5 - (β 0 + 2 * β 1)), sq_nonneg (7 - (β 0 + 3 * β 1))]
    have h2 : 7 - (β 0 + 3 * β 1) = 0 := by
      nlinarith [sq_nonneg (5 - (β 0 + 2 * β 1)), sq_nonneg (3 - (β 0 + β 1))]
    ext i
    fin_cases i <;> simp [lineRight] <;> linarith

theorem fitAvailable_two : ∀ right, FitAvailable 6 xs ys (kernel 4 unif) right 2 1 := by
  intro right
  refine ⟨one_pos, ?_⟩
  cases right
  · refine existsUnique_isMinOn (x₀ := quadLeft) (fun β => by rw [objective_left_two]; positivity)
      (by rw [objective_left_two]; simp [quadLeft]) fun β hβ => ?_
    rw [objective_left_two] at hβ
    have h1 : β 0 - 3 * β 1 + 9 * β 2 = 0 := by
      nlinarith [sq_nonneg (β 0 - 2 * β 1 + 4 * β 2), sq_nonneg (β 0 - β 1 + β 2)]
    have h2 : β 0 - 2 * β 1 + 4 * β 2 = 0 := by
      nlinarith [sq_nonneg (β 0 - 3 * β 1 + 9 * β 2), sq_nonneg (β 0 - β 1 + β 2)]
    have h3 : β 0 - β 1 + β 2 = 0 := by
      nlinarith [sq_nonneg (β 0 - 3 * β 1 + 9 * β 2), sq_nonneg (β 0 - 2 * β 1 + 4 * β 2)]
    ext i
    fin_cases i <;> simp [quadLeft] <;> linarith
  · refine existsUnique_isMinOn (x₀ := quadRight)
      (fun β => by rw [objective_right_two]; positivity)
      (by rw [objective_right_two]; norm_num [quadRight]) fun β hβ => ?_
    rw [objective_right_two] at hβ
    have h1 : 3 - (β 0 + β 1 + β 2) = 0 := by
      nlinarith [sq_nonneg (5 - (β 0 + 2 * β 1 + 4 * β 2)),
        sq_nonneg (7 - (β 0 + 3 * β 1 + 9 * β 2))]
    have h2 : 5 - (β 0 + 2 * β 1 + 4 * β 2) = 0 := by
      nlinarith [sq_nonneg (3 - (β 0 + β 1 + β 2)), sq_nonneg (7 - (β 0 + 3 * β 1 + 9 * β 2))]
    have h3 : 7 - (β 0 + 3 * β 1 + 9 * β 2) = 0 := by
      nlinarith [sq_nonneg (3 - (β 0 + β 1 + β 2)), sq_nonneg (5 - (β 0 + 2 * β 1 + 4 * β 2))]
    ext i
    fin_cases i <;> simp [quadRight] <;> linarith

-- The selected coefficients are the unique minimizers, here the coefficients of the lines.
theorem coeffs_right_one :
    (localPolynomialEstimators 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
      unif_bddAbove true 1 1 (fitAvailable_one true)).val = lineRight :=
  (fitAvailable_one true).2.unique (localPolynomialEstimators _ _ _ _ _ _ _ _ _ _ _ _ _).2
    (isMinOn_iff.2 fun β _ => by
      rw [objective_right_one, objective_right_one]
      norm_num [lineRight]
      positivity)

theorem coeffs_left_one :
    (localPolynomialEstimators 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
      unif_bddAbove false 1 1 (fitAvailable_one false)).val = lineLeft :=
  (fitAvailable_one false).2.unique (localPolynomialEstimators _ _ _ _ _ _ _ _ _ _ _ _ _).2
    (isMinOn_iff.2 fun β _ => by
      rw [objective_left_one, objective_left_one]
      simp [lineLeft]
      positivity)

theorem coeffs_right_two :
    (localPolynomialEstimators 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
      unif_bddAbove true 2 1 (fitAvailable_two true)).val = quadRight :=
  (fitAvailable_two true).2.unique (localPolynomialEstimators _ _ _ _ _ _ _ _ _ _ _ _ _).2
    (isMinOn_iff.2 fun β _ => by
      rw [objective_right_two, objective_right_two]
      norm_num [quadRight]
      positivity)

theorem coeffs_left_two :
    (localPolynomialEstimators 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
      unif_bddAbove false 2 1 (fitAvailable_two false)).val = quadLeft :=
  (fitAvailable_two false).2.unique (localPolynomialEstimators _ _ _ _ _ _ _ _ _ _ _ _ _).2
    (isMinOn_iff.2 fun β _ => by
      rw [objective_left_two, objective_left_two]
      simp [quadLeft]
      positivity)

-- The sharp RD estimate is the jump of the intercepts, `1 - 0`.
example : sharpRDEstimate 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg unif_bddAbove 1
    fitAvailable_one = 1 := by
  simp only [sharpRDEstimate, rdEstimate, derivativeEstimate, coeffs_right_one, coeffs_left_one]
  simp [unitVector, lineRight, lineLeft, dotProduct, Fin.sum_univ_two]

-- The local-linear estimate of the jump of the slope is `2 - 0`.
example : rdEstimate 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg unif_bddAbove 1 1 1
    fitAvailable_one = 2 := by
  simp only [rdEstimate, derivativeEstimate, coeffs_right_one, coeffs_left_one]
  simp [unitVector, lineRight, lineLeft, dotProduct, Fin.sum_univ_two]

-- The scaled Gram matrices of the local-linear fits.
theorem gram_right : gram 6 xs (kernel 4 unif) true 1 1 = !![1 / 2, 1; 1, 7 / 3] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gram, weightedGram, design, Matrix.mul_apply, sideWeight,
      bandwidthKernel, kernel, unif, regressor, Fin.sum_univ_six, xs, indicator] <;>
    norm_num

theorem gram_left : gram 6 xs (kernel 4 unif) false 1 1 = !![1 / 2, -1; -1, 7 / 3] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gram, weightedGram, design, Matrix.mul_apply, sideWeight,
      bandwidthKernel, kernel, unif, regressor, Fin.sum_univ_six, xs, indicator] <;>
    norm_num

theorem isUnit_det_gram : ∀ right, IsUnit (gram 6 xs (kernel 4 unif) right 1 1).det := by
  intro right
  cases right
  · rw [gram_left, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    norm_num
  · rw [gram_right, isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    norm_num

theorem biasCorrectionAvailable :
    BiasCorrectionAvailable 6 xs ys (kernel 4 unif) 1 2 1 1 :=
  ⟨fitAvailable_one, fitAvailable_two, isUnit_det_gram⟩

-- The local-quadratic fits have no `x²` term, so the bias correction vanishes.
example : sharpRDBiasCorrectedEstimate 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
    unif_bddAbove 1 1 biasCorrectionAvailable = 1 := by
  simp only [sharpRDBiasCorrectedEstimate, sharpRDBias, correctionBias, sharpRDEstimate,
    rdEstimate, derivativeEstimate, coeffs_right_one, coeffs_left_one, coeffs_right_two,
    coeffs_left_two]
  simp [unitVector, lineRight, lineLeft, quadRight, quadLeft, dotProduct, Fin.sum_univ_two]

-- The same, through the general bias-corrected estimator with `(p, q) = (1, 2)`.
example : biasCorrectedEstimate 6 (by norm_num) xs ys 4 (by norm_num) unif unif_nonneg
    unif_bddAbove 1 2 (by decide) 1 1 biasCorrectionAvailable = 1 := by
  simp only [biasCorrectedEstimate, correctionBias, rdEstimate, derivativeEstimate,
    coeffs_right_one, coeffs_left_one, coeffs_right_two, coeffs_left_two]
  simp [unitVector, lineRight, lineLeft, quadRight, quadLeft, dotProduct, Fin.sum_univ_two]

-- The scaled moment vector of the right local-linear fit for `x²`.
theorem moment_right : moment 6 xs (kernel 4 unif) true 1 2 1 = ![7 / 3, 6] := by
  ext a
  fin_cases a <;>
    simp [moment, design, weights, scaledPower, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      sideWeight, bandwidthKernel, kernel, unif, regressor, Fin.sum_univ_six, xs, indicator] <;>
    norm_num

-- The bias constant of the right local-linear fit for `x²`: `e₀' Γ⁻¹ ϑ = -10/3`.
example : biasConstant 6 (by norm_num) xs (kernel 4 unif) true 1 0 2 1 one_pos
    (isUnit_det_gram true) = -10 / 3 := by
  simp only [biasConstant, gram_right, moment_right]
  simp [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, unitVector]
  norm_num

end DomainsTest.Economics.LocalPolynomialRegressionDiscontinuity
