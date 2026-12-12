/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.CovariateAdjustedLDScore

/-!
# Tests of covariate-adjusted in-sample LD scores

Each score is the LD score of the residualized and restandardized genotypes, and with no
covariates the residualization is the identity.
-/

namespace DomainsTest.Biology.StatisticalGenetics.CovariateAdjustedLDScore

open MathlibExt.Biology.StatisticalGenetics.LDScore
  WantedExt.Biology.CovariateAdjustedLDScoreWanted
open scoped Matrix

example {N M K S : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin K) ℝ)
    (sample : Fin S → Fin N) (hN : 0 < N) (hM : 0 < M) (hS : 0 < S)
    (hX : IsStandardized X) (hC : ∀ k, ∑ i, C i k = 0)
    (hGram : (Cᵀ * C).det ≠ 0) (hSample : Function.Injective sample) (j : Fin M) :
    (covariateAdjustedInSampleLDScore X C sample hN hM hS hX hC hGram hSample).1 j =
      ldScore (sampledStandardizedGenotypes (residualGenotypes X C) sample) j :=
  (covariateAdjustedInSampleLDScore X C sample hN hM hS hX hC hGram hSample).2 j

example {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) :
    residualGenotypes X (0 : Matrix (Fin N) (Fin 0) ℝ) = X := by
  simp [residualGenotypes]

end DomainsTest.Biology.StatisticalGenetics.CovariateAdjustedLDScore
