/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.SemiSupervisedMean
import Mathlib.Tactic.NormNum

/-!
# Tests for the cross-fitted semi-supervised estimator of a mean

An explicit estimate with two labeled and two unlabeled observations in two folds; the fold
estimate without unlabeled observations, which is the fold's mean outcome for any coefficients;
and the unbiasedness for coefficients that do not depend on the data.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SemiSupervisedMean

open MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.SemiSupervisedMean

/-- Two labeled observations $(X_1, Y_1) = (1, 2)$ and $(X_2, Y_2) = (3, 4)$, two unlabeled
covariates $X_3 = 2$ and $X_4 = 0$, the folds $I_1 = \{1\}$, $I'_1 = \{3\}$, $I_2 = \{2\}$ and
$I'_2 = \{4\}$, and the coefficients $\hat\beta^{(-1)} = (1, 1)$ and $\hat\beta^{(-2)} = (0, 2)$.
Both folds have $\hat\mu^{(k)} = (1, 3/2)$; the fold estimates are $5/2 + 0$ and $3 - 2$, so
$\hat\theta = 7/4$. -/
theorem crossFittedMean_example :
    crossFittedMean (n := 2) (m := 2) (q := 1) (K := 2) ![![1], ![3]] ![2, 4] ![![2], ![0]]
      ![{0}, {1}] ![{0}, {1}] ![![1, 1], ![0, 2]] = 7 / 4 := by
  simp [crossFittedMean, foldEstimate, foldCovariateMean, augment, Fin.sum_univ_two,
    Matrix.cons_dotProduct, Matrix.vecHead, Matrix.vecTail]
  norm_num

/-- Without unlabeled observations in the fold, the fold estimate is the fold's mean outcome
$\bar Y_I$, whatever the coefficients. -/
theorem foldEstimate_of_empty {n m q : ℕ} (XL : Fin n → Fin q → ℝ) (Y : Fin n → ℝ)
    (XU : Fin m → Fin q → ℝ) (I : Finset (Fin n)) (b : Fin (q + 1) → ℝ) :
    foldEstimate XL Y XU I ∅ b = (∑ i ∈ I, Y i) / I.card := by
  rw [foldEstimate_eq]
  simp [foldCovariateMean]

/-- With coefficients $\hat\beta^{(-k)} = b_k$ that do not depend on the data, on a probability
space, with $K \ge 1$ and nonempty labeled folds, the estimator is unbiased for any integrable
covariates with a common mean and integrable outcomes of mean $\theta$: the independence
hypotheses hold for constants. -/
theorem integral_crossFittedMean_const {n m q K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {XL : Fin n → Ω → Fin q → ℝ} {Y : Fin n → Ω → ℝ}
    {XU : Fin m → Ω → Fin q → ℝ} {I : Fin K → Finset (Fin n)} {I' : Fin K → Finset (Fin m)}
    {θ : ℝ} {μX : Fin q → ℝ} (b : Fin K → Fin (q + 1) → ℝ) (hK : 0 < K)
    (hI : ∀ k, (I k).Nonempty) (hY : ∀ i, Integrable (Y i) P) (hYθ : ∀ i, ∫ ω, Y i ω ∂P = θ)
    (hXL : ∀ i c, Integrable (fun ω => XL i ω c) P)
    (hXU : ∀ j c, Integrable (fun ω => XU j ω c) P)
    (hμL : ∀ i c, ∫ ω, XL i ω c ∂P = μX c) (hμU : ∀ j c, ∫ ω, XU j ω c ∂P = μX c) :
    ∫ ω, crossFittedMean (fun i => XL i ω) (fun i => Y i ω) (fun j => XU j ω) I I' b ∂P = θ :=
  integral_crossFittedMean (β := fun k _ => b k) hK hI hY hYθ hXL hXU hμL hμU
    (fun _ _ => integrable_const _) (fun k i _ => indepFun_const_right (XL i) (b k))
    (fun k j _ => indepFun_const_right (XU j) (b k))

end DomainsTest.Biology.StatisticalGenetics.SemiSupervisedMean
