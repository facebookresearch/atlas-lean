/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SBayesR

/-! # Tests for the SBayesR likelihood and Bayesian hierarchy

* The diagonal square roots: off-diagonal entries, diagonal entries, and the `0` convention of
  `invHalfDiag` for a nonpositive entry.
* `retain` on a marker effect and on each variance.
* A one-component BayesR prior with a zero multiplier is the point mass at `0`.
* A reference likelihood at a negative residual variance is the point mass at its mean.
* SNP heritability at zero marker effects is `0`.
* A use of `summary_likelihood_bayesr`: SNP heritability is below `1` at every state with positive
  residual variance.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SBayesR

open MeasureTheory ProbabilityTheory Matrix WithLp WantedExt.Biology.SBayesRWanted
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Probability.FiniteProbability
open Domains.Biology.StatisticalGenetics.BayesABPriors (scaledInverseChiSquare)
open scoped MatrixOrder

-- Off the diagonal both square roots vanish.
example {p : ℕ} (d : Fin p → ℝ) {j k : Fin p} (h : j ≠ k) :
    halfDiag d j k = 0 ∧ invHalfDiag d j k = 0 := by
  simp [halfDiag, invHalfDiag, h]

-- On the diagonal they are `√(d j)` and its inverse.
example {p : ℕ} (d : Fin p → ℝ) (j : Fin p) :
    halfDiag d j j = Real.sqrt (d j) ∧ invHalfDiag d j j = (Real.sqrt (d j))⁻¹ := by
  simp [halfDiag, invHalfDiag]

-- A nonpositive entry gives the entry `0` of `invHalfDiag`.
example {p : ℕ} (d : Fin p → ℝ) (j : Fin p) (h : d j ≤ 0) : invHalfDiag d j j = 0 := by
  simp [invHalfDiag, Real.sqrt_eq_zero'.2 h]

-- `retain` forgets the selected marker effect.
example (β : Fin 2 → ℝ) (v s : ℝ) :
    retain (p := 2) 0 (β, v, s) = (Function.update β 0 0, v, s) := by
  simp [retain]

-- `retain` forgets the effect variance at index `p` and the residual variance at `p + 1`.
example (β : Fin 2 → ℝ) (v s : ℝ) :
    retain (p := 2) 2 (β, v, s) = (β, 0, s) ∧ retain (p := 2) 3 (β, v, s) = (β, v, 0) := by
  constructor <;> simp [retain]

-- A one-component BayesR prior with a zero multiplier is the point mass at `0`.
example (v : ℝ) : markerPrior ![1] ![0] v = Measure.dirac 0 := by
  simp [markerPrior, gaussianReal_zero_var]

-- A reference likelihood at a negative residual variance is the point mass at its mean.
example {p : ℕ} (d : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) (β : Fin p → ℝ) (v : ℝ) :
    referenceLikelihood d B (β, v, -1) =
      Measure.dirac (toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 β)) := by
  change multivariateGaussian _ (max (-1 : ℝ) 0 • _) = _
  rw [max_eq_right (by norm_num), zero_smul, multivariateGaussian, CFC.sqrt_zero, map_zero]
  simp

-- SNP heritability at zero marker effects is `0`.
example {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v s : ℝ) :
    snpHeritability X (0, v, s) = 0 := by
  simp [snpHeritability, sampleVarUnbiased, MathlibExt.Probability.Causality.popVar,
    MathlibExt.Probability.Causality.popMean]

-- Under the hypotheses of `summary_likelihood_bayesr`, SNP heritability is below `1` at every
-- state with positive residual variance.
example (n p C : ℕ) (hn : 0 < n) (hp : 0 < p) (hC : 0 < C)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ j, ∑ i, X i j = 0) (hD : ∀ j, 0 < (Xᵀ * X) j j)
    (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    (se : Fin p → ℝ) (ns : Fin p → ℕ) (hns : ∀ j, 0 < ns j)
    (hrec : ∀ j, 0 < se j ^ 2 + GenomicPrediction.marginalEstimate X y j ^ 2 / ns j)
    (Bhat : Matrix (Fin p) (Fin p) ℝ) (hBhat : Bhat.PosSemidef)
    (hBhat_diag : ∀ j, Bhat j j = 1)
    (π γ : Fin C → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    (hγ : ∀ c, 0 ≤ γ c) (hγ_zero : γ ⟨0, hC⟩ = 0)
    (νβ sβ νε sε : ℝ) (hνβ : 0 < νβ) (hsβ : 0 < sβ)
    (hνε : 0 < νε) (hsε : 0 < sε)
    (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (hβscale : μ.map (fun θ => θ.2.1) = scaledInverseChiSquare νβ sβ)
    (hεscale : μ.map (fun θ => θ.2.2) = scaledInverseChiSquare νε sε)
    (hprior : ∀ᵐ v ∂μ.map (fun θ => θ.2.1),
      (μ.map (fun θ => (θ.2.1, θ.1))).condKernel v =
        Measure.pi (fun _ : Fin p => markerPrior π γ v))
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ]
    (hsampling : ∀ θ, κ θ =
      (multivariateGaussian 0 ((max θ.2.2 0) • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun ε => toLp 2 (GenomicPrediction.marginalEstimate X (X *ᵥ θ.1 + ofLp ε))))
    (θ : State p) (hθ : 0 < θ.2.2) :
    snpHeritability X θ < 1 :=
  ((summary_likelihood_bayesr n p C hn hp hC X hX hD y hy se ns hns hrec Bhat hBhat hBhat_diag
    π γ hπ hπ_sum hγ hγ_zero νβ sβ νε sε hνβ hsβ hνε hsε μ hβscale hεscale hprior κ
    hsampling).2.2.2.2.2.2.2.2.2.2.2.2.2.2 θ hθ).2.2.2

end DomainsTest.Biology.StatisticalGenetics.SBayesR
