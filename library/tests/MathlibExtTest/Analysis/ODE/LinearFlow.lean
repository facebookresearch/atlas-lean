/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LinearFlow

/-! Tests: the flow of the zero operator is constant, the identity functional is conserved by the
flow of `0`, and the exponential series of `0` splits with remainder term `0`. -/

namespace MathlibExtTest.Analysis.ODE.LinearFlow

open MathlibExt.Analysis.ODE.LinearFlow

/-- The flow of the zero operator stays at its initial value. -/
example (t : ℝ) (f : ℝ) : linearFlow (0 : ℝ →L[ℝ] ℝ) t f = f := by
  simp [linearFlow]

/-- The flow of the zero operator conserves every functional. -/
example (φ : ℝ →L[ℝ] ℝ) (t f : ℝ) : φ (linearFlow (0 : ℝ →L[ℝ] ℝ) t f) = φ f :=
  apply_linearFlow_eq (fun _ => by simp) f t

/-- The integrated equation for the identity operator: `exp(t) f - f = ∫₀ᵗ exp(s) f ds`. -/
example (t f : ℝ) : linearFlow (ContinuousLinearMap.id ℝ ℝ) t f - f =
    ∫ s in (0 : ℝ)..t, linearFlow (ContinuousLinearMap.id ℝ ℝ) s f := by
  simpa using linearFlow_sub (ContinuousLinearMap.id ℝ ℝ) f t

/-- The exponential series splits at every order. -/
example (a : ℝ) (t : ℝ) : ∃ R : ℝ, NormedSpace.exp (t • a) = 1 + t * a + t ^ 2 * (a ^ 2 * R) := by
  obtain ⟨R, hR⟩ := exp_smul_eq_sum_add a t 1
  refine ⟨R, ?_⟩
  rw [hR]
  simp [Finset.sum_range_succ, smul_eq_mul]

end MathlibExtTest.Analysis.ODE.LinearFlow
