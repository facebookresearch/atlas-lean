/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp

/-!
# Tests for the finite rescaled-time blow-up of the stochastic tumour model

Values of the explicit radius `(1 - 2 τ)^{-1/2}`, and the two sides of the maximal horizon `1/2`
of the growing instance: a pathwise state exists on `[0, 1/4]` and none exists on `[0, 1]`.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp

open Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour
open Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp

/-- The explicit radius starts at `η₀ = 1`. -/
example : blowUpRadius 0 = 1 := by
  simp [blowUpRadius]

/-- At `τ = 3/8` the explicit radius has doubled: `(1 - 3/4)^{-1/2} = 2`. -/
example : blowUpRadius (3 / 8) = 2 := by
  rw [blowUpRadius, show (1 : ℝ) - 2 * (3 / 8) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- With the zero control the growing instance has a pathwise state on `[0, 1/4]`, along every
path. -/
example (B : ℝ → Fin 1 → ℝ) :
    ∃ S, growthModel.IsPathwiseState growthData B 6 (1 / 4) blowUpControl S :=
  exists_isPathwiseState_iff.2 (by norm_num)

/-- No control gives the growing instance a pathwise state on `[0, 1]`. -/
example (B : ℝ → Fin 1 → ℝ) (u : Control) :
    ¬ ∃ S, growthModel.IsPathwiseState growthData B 6 1 u S := by
  rintro ⟨S, hS⟩
  have := lt_half_of_isPathwiseState hS
  norm_num at this

/-- The horizon `1/2` itself is excluded. -/
example (B : ℝ → Fin 1 → ℝ) :
    ¬ ∃ S, growthModel.IsPathwiseState growthData B 6 (1 / 2) blowUpControl S := by
  rw [exists_isPathwiseState_iff]
  exact lt_irrefl _

end DomainsTest.Biology.CancerGenomics.StochasticFreeBoundaryTumourBlowUp
