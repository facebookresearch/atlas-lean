/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair

/-!
# Tests for the entire solution pair of the free radial equation

* Every linear combination of the pair is differentiable at each `r > 0`.
* The pair depends continuously on the energy at `z = 0`.
* Every solution of the equation is a linear combination of the pair.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.FreeRadialSolutionPair

open MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair

/-- Every linear combination of the pair is differentiable at each `r > 0`. -/
example (ℓ : ℕ) : ∃ F G : ℂ → ℝ → ℂ, ∀ (z a b : ℂ) (r : ℝ), 0 < r →
    DifferentiableAt ℝ (fun s => a * F z s + b * G z s) r := by
  obtain ⟨F, G, -, -, h⟩ := free_radial_entire_solution_pair ℓ
  exact ⟨F, G, fun z a b r hr => ((h z _).2 ⟨a, b, fun _ _ => rfl⟩ r hr).1⟩

/-- The pair depends continuously on the energy at `z = 0`. -/
example (ℓ : ℕ) : ∃ F G : ℂ → ℝ → ℂ, ∀ r : ℝ, 0 < r →
    ContinuousAt (fun z => F z r) 0 ∧ ContinuousAt (fun z => G z r) 0 := by
  obtain ⟨F, G, h, -, -⟩ := free_radial_entire_solution_pair ℓ
  exact ⟨F, G, fun r hr => ⟨((h r hr).1 0).continuousAt, ((h r hr).2 0).continuousAt⟩⟩

/-- Every solution of the equation is a linear combination of the pair. -/
example (ℓ : ℕ) : ∃ F G : ℂ → ℝ → ℂ, ∀ (z : ℂ) (u : ℝ → ℂ),
    (∀ r : ℝ, 0 < r → DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
      -deriv (deriv u) r + (ℓ * (ℓ + 1) / (r : ℂ) ^ 2) * u r = z * u r) →
    ∃ a b : ℂ, ∀ r : ℝ, 0 < r → u r = a * F z r + b * G z r := by
  obtain ⟨F, G, -, -, h⟩ := free_radial_entire_solution_pair ℓ
  exact ⟨F, G, fun z u hu => (h z u).1 hu⟩

end MathlibExtTest.Analysis.SpecialFunctions.FreeRadialSolutionPair
