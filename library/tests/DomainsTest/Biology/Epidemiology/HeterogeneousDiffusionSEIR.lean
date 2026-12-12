/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR
import Mathlib.Tactic.Ring

open Domains.Biology.Epidemiology.HeterogeneousDiffusionSEIR
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MeasureTheory Filter Set
open scoped ENNReal

private theorem zero_energy {d : ℕ} (D : Region d) : IsEnergyState D 0 0 := by
  intro c
  refine ⟨memLqSobolev_zero 2 1 2 D.finalTime D.space,
    memCSobolev_zero 0 D.finalTime D.space, ?_, ?_⟩
  · simp [dualTimeDerivNorm_zero]
  · intro j
    refine ⟨MemLp.zero, ae_of_all _ fun t => ?_⟩
    exact isWeakDerivOn_zero D.space (Pi.single j 1)

-- The time traces and boundary identities admit the zero state and zero adjoint.
example {d : ℕ} (D : Region d) (r : Rates) (β : Reactions d) (κ : Diffusivity d) :
    IsWeakSolution D r β κ 0 0 0 := by
  refine ⟨zero_energy D, fun c => ⟨MemLp.zero, ae_of_all _ (fun _ => le_rfl), .rfl, ?_⟩⟩
  intro ψ _
  simp [reaction]

example {d : ℕ} (D : Region d) (r : Rates) (β : Reactions d)
    (bi' be' : TimePoint d → ℝ → ℝ) (κ : Mobility d) (target : Set (E d)) :
    IsAdjoint D r β bi' be' κ target 0 0 0 := by
  refine ⟨zero_energy D, fun c => ⟨.rfl, ?_⟩⟩
  intro ψ _
  simp

-- All transfers between compartments cancel in the total population equation.
example {d : ℕ} (r : Rates) (β : Reactions d) (q : TimePoint d) (u : Compartment → ℝ) :
    (∑ c, reaction r β q u c) = 0 := by
  norm_num [Fin.sum_univ_succ, reaction]
  ring

-- The linearized transfers also sum to zero, so their transpose annihilates constants.
example {d : ℕ} (r : Rates) (β : Reactions d) (bi' be' : TimePoint d → ℝ → ℝ)
    (q : TimePoint d) (u w : Compartment → ℝ) :
    (∑ c, reactionLinearized r β bi' be' q u w c) = 0 := by
  norm_num [Fin.sum_univ_succ, reactionLinearized]
  ring

-- Changing the state density does not change a mobility coefficient.
example {d : ℕ} (κ : Mobility d) (c : Compartment) (q : TimePoint d) (n₁ n₂ : ℝ) :
    constantInDensity κ c q n₁ = constantInDensity κ c q n₂ := rfl
