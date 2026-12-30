/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PoissonKalmanFilter
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Prod
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Statistics.LinearModel.RandomDesign

/-!
# Tests for the Poisson Kalman filter

* Conditioning a Poisson count on a constant, the uncorrelatedness of the Poisson observation noise
  recovers the mean $r$ of the Poisson law of rate $r$.
* A one-dimensional filter with constant state $1$, started at $1$, that observes the same Poisson
  count at every step, with arbitrary gains, is unbiased at every step.
* With conditionally independent Poisson counts and an unbiased forecast, the Kalman gain built
  from the count-noise covariance $\operatorname{diag}(B\,\mathbb E x)$ minimizes the mean squared
  error when $B P B^{\mathsf T} + \operatorname{diag}(B\,\mathbb E x)$ is invertible.
-/

namespace DomainsTest.Biology.PoissonKalmanFilter

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.Sequence.KalmanFilter
open Domains.Biology.Epidemiology.PoissonKalmanFilter
open scoped NNReal

/-- The uncorrelatedness of the Poisson observation noise, conditioned on a constant, gives the
mean of the Poisson law. -/
theorem poisson_mean (r : ℝ≥0) : ∫ k, (k : ℝ) ∂(poissonMeasure r) = r := by
  have hc := condDistrib_ae_eq_const_of_indepFun (μ := poissonMeasure r) aemeasurable_const
    (indepFun_const_left () id) HasLaw.id
  have h := integral_mul_count_sub_rate (μ := poissonMeasure r) (X := fun _ => ()) (z := id)
    measurable_const measurable_id (lam := fun _ => r) measurable_const hc
    (φ := fun _ => (1 : ℝ)) measurable_const
    (((integrable_natCast_poissonMeasure r).sub (integrable_const (r : ℝ))).congr
      (Filter.Eventually.of_forall fun k => by simp))
  simp only [one_mul, id] at h
  rw [integral_sub (integrable_natCast_poissonMeasure r) (integrable_const _), integral_const,
    sub_eq_zero] at h
  simpa using h

/-- The state `(1)`. -/
private noncomputable def one₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1

/-- The filter with unit dynamics and observation matrices that observes the count `m` at every
step, with gains `K`, started at `(1)`. -/
private noncomputable def xhatEx (K : ℕ → Matrix (Fin 1) (Fin 1) ℝ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => fun _ => one₁
  | k + 1 => fun m =>
      toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (xhatEx K k m) + 0 +
        toEuclideanLin (K (k + 1)) (WithLp.toLp 2 (fun _ => (m : ℝ)) -
          toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (xhatEx K k m) + 0))

/-- Observing the same Poisson count of rate `1` at every step, with arbitrary gains, the filter
stays unbiased. -/
theorem repeated_count_unbiased (K : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (k : ℕ) :
    ∫ m, xhatEx K k m 0 ∂(poissonMeasure 1) = 1 := by
  have hmap : (poissonMeasure 1).map (fun _ => one₁) = Measure.dirac one₁ := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hcond : ∀ (_ : ℕ) (j : Fin 1), condDistrib (fun m : ℕ => m) (fun _ => one₁)
      (poissonMeasure 1) =ᵐ[(poissonMeasure 1).map fun _ => one₁]
        fun a => poissonMeasure (Real.toNNReal (toEuclideanLin 1 a j)) := by
    intro _ j
    have hc := condDistrib_ae_eq_const_of_indepFun (μ := poissonMeasure 1)
      (aemeasurable_const (b := one₁)) (indepFun_const_left one₁ fun m : ℕ => m) HasLaw.id
    have hpt : ∀ᵐ a ∂((poissonMeasure 1).map fun _ => one₁), a = one₁ := by
      rw [hmap, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [hc, hpt] with a ha ha'
    rw [ha, ha', Kernel.const_apply]
    simp [one₁]
  have h := poissonFilter_unbiased (poissonMeasure 1) 1 1 (fun _ => 0) K (fun _ _ => one₁)
    (fun _ _ => 0) (xhatEx K) (fun _ m _ => m) (fun _ _ => by simp)
    (fun _ => measurable_const) (fun _ _ => measurable_id) (fun _ _ _ => by simp [one₁])
    hcond (fun _ => integrable_const _) (fun _ _ => ⟨integrable_const _, by simp⟩)
    (fun _ _ => integrable_natCast_poissonMeasure 1) (fun _ _ => rfl)
    (fun _ => integrable_const _) (fun _ => by simp only [xhatEx]) k 0
  rw [h]
  simp [one₁]

/-- With conditionally independent Poisson counts, the Kalman gain built from the count-noise
covariance `diag(B E x)` minimizes the mean squared error among all gains. -/
example {Ω α n p : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Matrix p n ℝ)
    (P : Matrix n n ℝ) (X : Ω → α) (hX : Measurable X) (x xPrior : Ω → EuclideanSpace ℝ n)
    (y : Ω → p → ℕ) (hym : ∀ j, Measurable fun ω => y ω j) (e : α → EuclideanSpace ℝ n)
    (he : Measurable e) (hxe : ∀ ω, x ω - xPrior ω = e (X ω)) (lam : α → p → ℝ≥0)
    (hlam : ∀ j, Measurable fun a => lam a j)
    (hrate : ∀ ω j, (lam (X ω) j : ℝ) = toEuclideanLin B (x ω) j)
    (hcond : ∀ j, condDistrib (fun ω => y ω j) X μ =ᵐ[μ.map X]
      fun a => poissonMeasure (lam a j))
    (hpair : ∀ i j, i ≠ j → condDistrib (fun ω => (y ω i, y ω j)) X μ =ᵐ[μ.map X]
      fun a => (poissonMeasure (lam a i)).prod (poissonMeasure (lam a j)))
    (hPrior₂ : ∀ i, MemLp (fun ω => (x ω - xPrior ω) i) 2 μ)
    (hNoise₂ : ∀ j, MemLp (fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j) 2 μ)
    (hPriorCov : ∀ i j,
      cov[fun ω => (x ω - xPrior ω) i, fun ω => (x ω - xPrior ω) j; μ] = P i j)
    (hP : P.PosSemidef) (hunb : ∀ i, ∫ ω, (x ω - xPrior ω) i ∂μ = 0)
    (hS : IsUnit (B * P * Bᵀ + diagonal fun j => ∫ ω, toEuclideanLin B (x ω) j ∂μ).det)
    (K : Matrix n p ℝ) :
    ∫ ω, ‖x ω - (xPrior ω + toEuclideanLin
      (gain B (diagonal fun j => ∫ ω, toEuclideanLin B (x ω) j ∂μ) ⟨0, P⟩)
        (WithLp.toLp 2 (fun j => (y ω j : ℝ)) - toEuclideanLin B (xPrior ω)))‖ ^ 2 ∂μ ≤
      ∫ ω, ‖x ω - (xPrior ω + toEuclideanLin K
        (WithLp.toLp 2 (fun j => (y ω j : ℝ)) - toEuclideanLin B (xPrior ω)))‖ ^ 2 ∂μ := by
  have hR := poissonNoise_covariance μ B X hX x y hym lam hlam hrate hcond hpair hNoise₂
  have hNoiseCov : ∀ i j, cov[fun ω => (y ω i : ℝ) - toEuclideanLin B (x ω) i,
      fun ω => (y ω j : ℝ) - toEuclideanLin B (x ω) j; μ] =
        (diagonal fun j => ∫ ω, toEuclideanLin B (x ω) j ∂μ) i j := fun i j => by
    rw [← hR, of_apply]
  have hRpsd : (diagonal fun j => ∫ ω, toEuclideanLin B (x ω) j ∂μ).PosSemidef :=
    posSemidef_diagonal_iff.2 fun j => integral_nonneg fun ω => by
      rw [← hrate]
      exact NNReal.coe_nonneg _
  exact (poissonKalman_gain μ B P _ X hX x xPrior y hym e he hxe lam hlam hrate hcond hPrior₂
    hNoise₂ hPriorCov hNoiseCov hP hRpsd).2.2 hunb hS K

end DomainsTest.Biology.PoissonKalmanFilter
