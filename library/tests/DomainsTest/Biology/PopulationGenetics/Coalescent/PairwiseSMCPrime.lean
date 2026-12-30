/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime

/-! # Tests for the pairwise SMC′ candidate kernel -/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime

example (t : Ioi (0 : ℝ)) : candidateKernel t univ = 1 := measure_univ

-- At height four, check the two winners, a tie below the root and a hit exactly at the root.
example : ∃ f : ℝ × ℝ × ℝ × ℝ → ℝ,
    candidateKernel ⟨4, by norm_num⟩ = ((cond volume (Ioo (0 : ℝ) 4)).prod
      ((expMeasure 1).prod ((expMeasure 1).prod (expMeasure 1)))).map f ∧
    f (1, 1, 2, 5) = 4 ∧ f (1, 2, 1, 5) = 2 ∧
    f (1, 1, 1, 5) = 4 ∧ f (1, 3, 4, 5) = 9 ∧ f (1, 4, 3, 5) = 9 := by
  refine ⟨_, rfl, ?_⟩
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime
