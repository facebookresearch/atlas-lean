/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.LargeEuler

/-! # The two root conditions -/

namespace MetaMathlibExt.OddPerfectSupport

example : cutoff = 2384185791015624 := by decide

example {N E : ℕ} (h : Candidate N E) (hs : E < cutoff) :
    5 ∈ N.primeFactors ∧ 7 ∈ N.primeFactors ∧ N.factorization 5 < 40 :=
  ⟨h.small_factors.1, h.small_factors.2, lt_of_not_ge (fun hk => hs.not_ge (h.large_euler hk))⟩

end MetaMathlibExt.OddPerfectSupport
