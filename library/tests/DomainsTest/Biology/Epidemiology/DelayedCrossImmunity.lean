/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayedCrossImmunity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for two-strain competition with delayed cross-immunity
-/

namespace DomainsTest.Biology.Epidemiology.DelayedCrossImmunity

open Domains.Biology.Epidemiology.DelayedCrossImmunity
open WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)

private noncomputable def rates : Params := ⟨6, 1, 1, 1, 1, 1, 1, 2 / 3⟩

example : rates.Admissible ∧ rates.R₁ = 3 ∧ rates.R₂ = 2 ∧ rates.invasionThreshold = 3 / 2 := by
  norm_num [Params.Admissible, Params.invasionThreshold, Params.R₁, Params.R₂, rates]

-- The current state is stationary only when the delayed infectious input is right.
example : rates.IsEquilibrium ![2, 3 / 2, 3 / 4, 1] := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i <;> norm_num [rates, Params.field]

example : rates.field ![2, 3 / 2, 3 / 4, 1] ![0, 4, 0, 0] = ![0, 0, 0, 5 / 2] := by
  funext i
  fin_cases i <;> norm_num [rates, Params.field]

-- Exactly at `R₂ = 1`, the formula does not give a strain-2-positive equilibrium.
example : let q := { rates with β₂ := 1 / 3 }; q.R₂ = 1 ∧ q.E₂ = q.E₀ := by
  dsimp
  constructor
  · norm_num [rates, Params.R₂]
  · funext i
    fin_cases i <;> norm_num [rates, Params.E₀, Params.E₂, Params.R₂]

-- The strain-1-only candidate gives an actual path, including its full history.
example (τ : ℝ) : rates.IsTrajectory τ (fun _ => rates.E₁) := by
  have h : rates.field rates.E₁ rates.E₁ = 0 := by
    funext i
    fin_cases i <;> norm_num [rates, Params.field, Params.E₁, Params.R₁]
  refine ⟨⟨fun _ => rates.E₁, ⟨continuousOn_const, ?_, ?_⟩,
    ⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩⟩, fun _ _ => rfl⟩
  · apply (Bornology.isBounded_singleton (x := rates.E₁)).subset
    rintro _ ⟨_, _, rfl⟩
    rfl
  · intro _ _ i
    fin_cases i <;> norm_num [rates, Params.E₁, Params.R₁]
  · change HasDerivWithinAt _ (rates.field rates.E₁ rates.E₁) _ _
    rw [h]
    exact hasDerivWithinAt_const _ _ _

-- With no delay the entire past used in the stability test has the value at time zero.
example {p : Params} {φ x : ℝ → Fin 4 → ℝ} (hφ : IsHistory 0 φ) (hx : p.IsSolution 0 φ x) :
    p.IsTrajectory 0 (fun t => x (max t 0)) := by
  simpa using hx.isTrajectory le_rfl hφ

-- At zero delay both Jacobians enter the determinant with coefficient one.
example (p : Params) (e : Fin 4 → ℝ) (z : ℂ) :
    p.charFun 0 e z =
      (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        ((jacobian (fun x => p.field x e) e).map Complex.ofReal +
          (jacobian (p.field e) e).map Complex.ofReal)).det := by
  simp [Params.charFun]

end DomainsTest.Biology.Epidemiology.DelayedCrossImmunity
