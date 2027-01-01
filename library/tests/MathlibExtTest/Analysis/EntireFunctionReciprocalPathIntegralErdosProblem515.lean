/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515

/-!
# Two different reciprocal powers on the same path
-/

open Filter MeasureTheory Set
open MathlibExt.Analysis.EntireFunctionReciprocalPathIntegralErdosProblem515Wanted

example (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) :
    ∃ γ : ℝ → ℂ, eVariationOn γ (Icc 0 1) = 1 ∧ Tendsto (fun t => ‖γ t‖) atTop atTop ∧
      IntegrableOn (fun t => ‖f (γ t)‖ ^ (-(1 / 2 : ℝ))) (Ici 0) ∧
      IntegrableOn (fun t => ‖f (γ t)‖ ^ (-(2 : ℝ))) (Ici 0) := by
  obtain ⟨γ, hv, htop, hi⟩ := pathWithFiniteReciprocalIntegrals_holds f hf hn
  exact ⟨γ, by simpa using hv 0 1 le_rfl zero_le_one, htop, hi _ (by positivity),
    hi _ (by positivity)⟩
