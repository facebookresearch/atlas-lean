/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ConservationFullJacobian
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Tests for `WantedExt.Biology.ConservationFullJacobianWanted`, on the one-reaction network
`A → B`: its stoichiometric matrix has one column, `-1` for `A` and `1` for `B`, and its
mass-action rate law is `s_A`. The network conserves the total `A + B`. -/

open scoped Matrix
open MathlibExt.Biology.Dynamics.SystemsBiology WantedExt.Biology.ConservationFullJacobianWanted

namespace DomainsTest.Biology.Dynamics.ConservationFullJacobian

-- The hypotheses are satisfiable: `(1, 1)` is a nonzero conservation relation of `A → B`.
example : (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧ (![1, 1] : Fin 2 → ℝ) ᵥ* !![-1; 1] = 0 := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  ext j
  fin_cases j
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

-- The mass-action rate law `s_A` is differentiable at every state.
example (s : Fin 2 → ℝ) : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => s 0) s :=
  differentiableAt_apply 0 s

-- The theorem then gives a singular full Jacobian at every state and rules out every
-- regular steady state.
example (e : Fin 1 → ℝ) (s : Fin 2 → ℝ) (σ : (Fin 1 → ℝ) → Fin 2 → ℝ) (e₀ : Fin 1 → ℝ) :
    Matrix.det ((!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
        unscaledElasticity (fun (_ : Fin 1) (s : Fin 2 → ℝ) => s 0) e s) = 0 ∧
      ¬ IsRegularSteadyState (!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ)
        (fun (_ : Fin 1) (s : Fin 2 → ℝ) => s 0) σ e₀ := by
  have hcons : (![1, 1] : Fin 2 → ℝ) ᵥ* !![-1; 1] = 0 := by
    ext j
    fin_cases j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h := conservation_fullJacobian_singular (!![-1; 1] : Matrix (Fin 2) (Fin 1) ℝ)
    (fun (_ : Fin 1) (s : Fin 2 → ℝ) => s 0) ⟨![1, 1], fun h => by simpa using congrFun h 0, hcons⟩
  exact ⟨(h.1 e s (fun _ => differentiableAt_apply 0 s) _ hcons).2.2.2, h.2 σ e₀⟩

end DomainsTest.Biology.Dynamics.ConservationFullJacobian
