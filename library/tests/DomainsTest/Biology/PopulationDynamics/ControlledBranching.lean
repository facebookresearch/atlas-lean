/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ControlledBranching

/-! # Comparing laws from a fixed initial population -/

open Domains.Biology.PopulationDynamics.ControlledBranching MeasureTheory ProbabilityTheory
open scoped NNReal

-- Two chains that stay at their common start agree regardless of their other rows.
example {P Q : ℕ → Measure ℕ} [∀ z, IsProbabilityMeasure (P z)] [∀ z, IsProbabilityMeasure (Q z)]
    (hp : P 2 = Measure.dirac 2) (hq : Q 2 = Measure.dirac 2) : SameLaw 2 P Q := by
  refine sameLaw_iff.mpr fun z hz => ?_
  have he : z = 2 := by
    induction hz with
    | refl => rfl
    | @tail i j _ hij hi =>
      change 0 < (P i).real {j} at hij
      by_contra hn
      simp [hi, hp, measureReal_def, Ne.symm hn] at hij
  rw [he, hp, hq]

-- Every size-dependent process can use its next-generation law as the control.
example (ξ : ℕ → Measure ℕ) [∀ z, IsProbabilityMeasure (ξ z)] (z : ℕ) :
    controlledStep (sizeStep ξ) (Measure.dirac 1) z = (ξ z).convPow z := by
  rw [(sizeStep_as_controlled ξ).2]
  rfl

-- The prescribed root family gives the actual offspring law, not just some representation.
example (ρ : ℕ → Measure ℕ) [∀ z, IsProbabilityMeasure (ρ z)]
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (start : ℕ) :
    SameLaw start (controlledStep (sizeStep ρ) ν)
      (sizeStep (fun z => (ρ z).bind ν.convPow)) := by
  have hφ := (sizeStep_as_controlled ρ).1
  exact sameLaw_of_control_roots (φ := sizeStep ρ) ρ rfl (fun _ _ _ => rfl)

-- A constant positive rate permits revival, even when each family has exactly one child.
example : ¬Representable 1 (controlledStep (fun _ => poissonMeasure 1) (Measure.dirac 1)) := by
  intro h
  have he := poisson_control_necessary (ψ := fun _ => 1) (ν := Measure.dirac 1)
    (by simp [measureReal_def]) h
  exact one_ne_zero he

-- A nondivisible control is no obstruction at a degenerate Poisson offspring rate.
example (p : unitInterval) : Representable 2
    (controlledStep (fun _ => binomial 1 p) (poissonMeasure 0)) := zero_poisson_offspring _

-- A zero-shape negative binomial at size zero allows arbitrary positive-size shapes.
example (start : ℕ) (ψ : ℕ → ℝ≥0) (q : unitInterval) (hq : 0 < (q : ℝ)) (h₀ : ψ 0 = 0) :
    Representable start (controlledStep (fun z => negativeBinomial (ψ z) q) (Measure.dirac 2)) :=
  negativeBinomial_control hq (.inl h₀)

example (p q : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hq : 0 < (q : ℝ)) :
    let φ := binControl (fun z => if z = 0 then 0 else 1) (fun _ => p)
    ¬DivisibleControl 2 φ (geometricMeasure q) ∧ Representable 2 (controlledStep φ
      (geometricMeasure q)) := by
  exact ⟨(nondivisible_example hp hp' hq).1, (nondivisible_example hp hp' hq).2.1⟩
