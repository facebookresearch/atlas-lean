/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.PiecewiseABC

open MeasureTheory MetaMathlibExt Matrix WithLp
open MathlibExt.Probability.Statistics.Bayesian.PiecewiseABC

-- With three observations the likelihood is the product over the transitions `x₁ → x₂` and
-- `x₂ → x₃`.
example (p : ℕ → ℕ → Unit → ℝ) (x : ℕ → ℕ) :
    markovLikelihood p x 3 () = p (x 2) (x 1) () * p (x 3) (x 2) () := by
  simp [markovLikelihood, show Finset.Icc 2 3 = {2, 3} by decide]

-- With one observation there is no transition, and the likelihood is `1`.
example (p : ℕ → ℕ → Unit → ℝ) (x : ℕ → ℕ) : markovLikelihood p x 1 () = 1 := by
  simp [markovLikelihood]

-- On `ℝ` with Lebesgue measure and radius `1`, the ABC likelihood of a constant transition density
-- is that constant.
example (c y z : ℝ) : abcTransition volume 1 (fun _ _ _ => c) y z () = c := by
  rw [abcTransition, setAverage_const] <;> simp [Real.volume_closedBall]

-- The hypotheses of the factorisation hold for three observations, a one-point parameter set with
-- its Dirac measure, and the constant prior and transition density `1`.
example : ∃ C > 0, ∀ θ, markovPosterior (Measure.dirac ()) (fun _ => (1 : ℝ))
    (fun _ _ _ => (1 : ℝ)) (fun _ => ()) 3 θ =
      C * ((1 : ℝ) ^ ((2 : ℤ) - 3) *
        ∏ i ∈ Finset.Icc 2 3, transitionPosterior (Measure.dirac ()) (fun _ => (1 : ℝ))
          (fun _ _ _ => (1 : ℝ)) (fun _ => ()) i θ) :=
  exists_markovPosterior_eq _ _ _ _ (by norm_num) (fun _ _ => by simp)
    (by simp [markovLikelihood])

-- The hypotheses of the implied-likelihood statement hold for three observations in `ℝ` with
-- Lebesgue measure and radius `1`, a one-point parameter set with its Dirac measure, and the
-- constant prior and transition density `1`.
example (x : ℕ → ℝ) (θ : Unit) :
    pwABCPosterior (Measure.dirac ()) (fun _ => (1 : ℝ))
        (transitionPosterior (Measure.dirac ()) (fun _ => (1 : ℝ))
          (abcTransition volume 1 (fun _ _ _ => (1 : ℝ))) x) 3 θ =
      markovPosterior (Measure.dirac ()) (fun _ => (1 : ℝ))
        (abcTransition volume 1 (fun _ _ _ => (1 : ℝ))) x 3 θ :=
  pwABCPosterior_abc_eq_markovPosterior _ _ _ _ _ _ (by norm_num) (fun _ _ => by
    rw [integral_dirac, mul_one, abcTransition, setAverage_const] <;>
      simp [Real.volume_closedBall]) θ

-- On `ℝ²` with two observations the Gaussian estimate is the single Gaussian factor, for every
-- Gaussian prior with a positive definite covariance matrix.
example (μpri : EuclideanSpace ℝ (Fin 2)) {Spri : Matrix (Fin 2) (Fin 2) ℝ} (hpri : Spri.PosDef)
    (m : ℕ → EuclideanSpace ℝ (Fin 2)) {Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hQ : (Q 2).PosDef)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    pwABCPosterior volume (multivariateGaussianPDFReal μpri Spri)
      (fun i => multivariateGaussianPDFReal (m i) (Q i)) 2 θ =
        multivariateGaussianPDFReal (m 2) (Q 2) θ := by
  have hu : IsUnit (Q 2).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hB : Q 2 = (∑ i ∈ Finset.Icc 2 2, (Q i)⁻¹)⁻¹ := by
    rw [Finset.Icc_self, Finset.sum_singleton, nonsing_inv_nonsing_inv _ hu]
  have ha : ofLp (m 2) = Q 2 *ᵥ ∑ i ∈ Finset.Icc 2 2, (Q i)⁻¹ *ᵥ ofLp (m i) := by
    rw [Finset.Icc_self, Finset.sum_singleton, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h0 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
  have hP : ((Q 2)⁻¹ - (((2 : ℕ) : ℝ) - 2) • Spri⁻¹).PosDef := by
    rw [h0, zero_smul, sub_zero]; exact hQ.inv
  have h := pwABCPosterior_gaussian 2 μpri hpri m
    (fun i hi => by rw [Finset.Icc_self, Finset.mem_singleton] at hi; exact hi ▸ hQ) hB ha hP θ
  rw [h0, zero_smul, sub_zero, zero_smul, sub_zero, nonsing_inv_nonsing_inv _ hu, mulVec_mulVec,
    mul_nonsing_inv _ hu, one_mulVec, toLp_ofLp] at h
  exact h

-- Boundary cases. With no observation the likelihood is also `1`.
example (p : ℕ → ℕ → Unit → ℝ) (x : ℕ → ℕ) : markovLikelihood p x 0 () = 1 := by
  simp [markovLikelihood]

-- A zero normalising integral (here for the zero measure) makes the one-transition posterior `0`.
example (prior : Unit → ℝ) (p : ℕ → ℕ → Unit → ℝ) (x : ℕ → ℕ) (i : ℕ) :
    transitionPosterior (0 : Measure Unit) prior p x i () = 0 := by
  simp [transitionPosterior]

-- A negative radius gives the empty ball, and the ABC likelihood `0`.
example (c y z : ℝ) : abcTransition volume (-1) (fun _ _ _ => c) y z () = 0 := by
  simp [abcTransition]

-- On `ℝ²` with one observation there is no factor (`B = 0` by the convention for the inverse of a
-- singular matrix), and the Gaussian estimate is the Gaussian prior density.
example (μpri : EuclideanSpace ℝ (Fin 2)) {Spri : Matrix (Fin 2) (Fin 2) ℝ} (hpri : Spri.PosDef)
    (m : ℕ → EuclideanSpace ℝ (Fin 2)) (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    pwABCPosterior volume (multivariateGaussianPDFReal μpri Spri)
      (fun i => multivariateGaussianPDFReal (m i) (Q i)) 1 θ =
        multivariateGaussianPDFReal μpri Spri θ := by
  have hu : IsUnit Spri.det := isUnit_iff_ne_zero.mpr hpri.det_pos.ne'
  have hempty : Finset.Icc 2 1 = ∅ := by decide
  have hB : (0 : Matrix (Fin 2) (Fin 2) ℝ) = (∑ i ∈ Finset.Icc 2 1, (Q i)⁻¹)⁻¹ := by
    rw [hempty, Finset.sum_empty, Matrix.inv_zero]
  have ha : (0 : Fin 2 → ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      ∑ i ∈ Finset.Icc 2 1, (Q i)⁻¹ *ᵥ ofLp (m i) := by
    rw [zero_mulVec]
  have h1 : ((1 : ℕ) : ℝ) - 2 = -1 := by norm_num
  have hP : ((0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ - (((1 : ℕ) : ℝ) - 2) • Spri⁻¹).PosDef := by
    rw [Matrix.inv_zero, h1, neg_one_smul, zero_sub, neg_neg]; exact hpri.inv
  have h := pwABCPosterior_gaussian 1 μpri hpri m (Q := Q) (fun i hi => by simp at hi) hB ha hP θ
  rw [Matrix.inv_zero, h1, neg_one_smul, zero_sub, neg_neg, nonsing_inv_nonsing_inv _ hu,
    mulVec_zero, neg_one_smul, zero_sub, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
    toLp_ofLp] at h
  exact h
