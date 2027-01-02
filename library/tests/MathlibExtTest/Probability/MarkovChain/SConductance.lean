/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.SConductance
import Mathlib.Probability.Kernel.Basic

/-!
# Tests for s-conductance and warm initial distributions
-/

namespace MathlibExtTest.Probability.MarkovChain.SConductance

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.MarkovChain.SConductance

variable {α : Type*} [MeasurableSpace α]

-- A kernel that ignores its starting point moves mass `ν B` out of every point, so the flow from
-- `A` to `B` is `ν B * π A`.
example (ν π : Measure α) (A B : Set α) :
    ergodicFlow (Kernel.const α ν) π A B = ν B * π A := by
  rw [ergodicFlow_eq]
  simp

-- Every measure is `1`-warm with respect to itself.
example (π : Measure α) : IsWarm π π 1 := by
  rw [isWarm_iff_forall]
  intro A _
  simp

-- A probability measure is warm with respect to itself with density bounded by one.
example (π : Measure α) [IsProbabilityMeasure π] :
    π ≪ π ∧ essSup (π.rnDeriv π) π ≤ (1 : ℝ≥0) :=
  isWarm_iff.1 (by rw [isWarm_iff_forall]; intro A _; simp)

-- For a unit mass, no measurable set has measure strictly between `0` and `1`, so the
-- `0`-conductance is the infimum of the empty set.
example (x : α) (P : Kernel α α) (π : ProbabilityMeasure α)
    (hπ : (π : Measure α) = Measure.dirac x) : sConductance P π ⟨0, by norm_num⟩ = ∞ := by
  rw [sConductance_eq_iInf]
  refine iInf_eq_top.2 fun A => iInf_eq_top.2 fun hA => iInf_eq_top.2 fun h0 =>
    iInf_eq_top.2 fun h1 => ?_
  rw [hπ, Measure.dirac_apply' x hA] at h0 h1
  by_cases hx : x ∈ A <;> simp [hx] at h0 h1

-- The flow out of a set equals the flow into it for a kernel that ignores its starting point and
-- moves to the invariant probability measure.
example (π : Measure α) [IsProbabilityMeasure π] {A : Set α} (hA : MeasurableSet A) :
    ergodicFlow (Kernel.const α π) π A Aᶜ = ergodicFlow (Kernel.const α π) π Aᶜ A :=
  (ergodicFlow_compl (by simp [Kernel.Invariant]) hA).2

end MathlibExtTest.Probability.MarkovChain.SConductance
