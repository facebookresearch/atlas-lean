/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliIntegralDerivativeIndicesFiniteAndMono

/-! # Tests for integral derivatives of Bernoulli polynomials -/

namespace MathlibExtTest.NumberTheory
namespace BernoulliDerivativeDenominatorBernoulliIntegralDerivativeIndicesFiniteAndMono

open MetaMathlibExt

example : ∃ N : ℕ, ∀ n > N, n ∉ bernoulliIntegralDerivativeIndices 3 := by
  obtain ⟨N, hN⟩ := (bernoulliIntegralDerivativeIndices_finite_and_mono.1 3 (by decide)).bddAbove
  exact ⟨N, fun _ hn h => hn.not_ge (hN h)⟩

example : 6 ∈ bernoulliIntegralDerivativeIndices 3 := by
  have step := bernoulliIntegralDerivativeIndices_finite_and_mono.2
  apply step 2 (by decide)
  apply step 1 (by decide)
  exact (bernoulli_derivative_integral_iff 6 (by decide)).1.mpr (by decide +kernel)

end BernoulliDerivativeDenominatorBernoulliIntegralDerivativeIndicesFiniteAndMono
end MathlibExtTest.NumberTheory
