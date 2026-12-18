/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.WrightFisherKernel
import Mathlib.Tactic

/-!
# Tests for Wright–Fisher kernels

The two updates with `δ = 1`, the total mass of a step of `P_{δ,p}` from item 1 of
`geometric_ergodicity`, item 2 at `δ = 1`, and item 3 for a constant reproduction probability,
which is `(0, 0)`-Lipschitz and does not depend on the state, so that the non-linear chain has the
invariant law of the linear one.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory unitInterval
open Domains.Biology.PopulationGenetics.WrightFisherKernel

namespace DomainsTest.Biology.PopulationGenetics.WrightFisherKernel

/-- With `δ = u = 1`, offspring of a type-`0` parent replace the whole population: from `x = 0`
the new fraction is `1`. -/
example : (updateZero 1 0 1 : ℝ) = 1 := by
  simp [updateZero]

/-- With `δ = u = 1`, offspring of a type-`1` parent replace the whole population: from `x = 1`
the new fraction is `0`. -/
example : (updateOne 1 1 1 : ℝ) = 0 := by
  simp [updateOne]

/-- Item 1 of `geometric_ergodicity` for the constant function `1`: a step of `P_{δ,p}` from
`x` has total mass `1`. -/
example (δ p x : I) : ∫ _, (1 : ℝ) ∂(kernel δ p x) = 1 := by
  rw [(geometric_ergodicity δ).1 p x measurable_const ⟨1, fun _ => by norm_num⟩]
  simp

/-- `(0 : I) < 1`. -/
theorem zero_lt_one' : (0 : I) < 1 := by
  change ((0 : I) : ℝ) < ((1 : I) : ℝ)
  simp

/-- Item 2 of `geometric_ergodicity` at `δ = 1`: `invariantLaw 1 p` is invariant for
`P_{1,p}`. -/
example (p : I) : (kernel 1 p).Invariant (invariantLaw 1 p : Measure I) :=
  ((geometric_ergodicity 1).2.1 zero_lt_one' p).1

/-- A constant reproduction probability `p` is `(0, 0)`-Lipschitz. -/
theorem isLipschitzInStateAndLaw_const (p : I) :
    IsLipschitzInStateAndLaw 0 0 (fun _ _ => p) := by
  intro x y μ ν
  simp

/-- Item 3 of `geometric_ergodicity` for a constant reproduction probability `p` and `δ = 1`:
the non-linear chain has an invariant law, and it is `invariantLaw 1 p`. -/
example (p : I) : ∃ η : ProbabilityMeasure I, nonlinearStep 1 (fun _ _ => p) η = η ∧
    η = invariantLaw 1 p := by
  obtain ⟨η, hfix, -, -, hconst⟩ := (geometric_ergodicity 1).2.2 zero_lt_one'
    (L₁ := 0) (L₂ := 0) (by norm_num) (isLipschitzInStateAndLaw_const p)
  exact ⟨η, hfix, (hconst fun _ _ _ => rfl).1⟩

end DomainsTest.Biology.PopulationGenetics.WrightFisherKernel
