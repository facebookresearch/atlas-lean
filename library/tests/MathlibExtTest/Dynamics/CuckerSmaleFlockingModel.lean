/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.CuckerSmaleFlockingModel

/-! # Tests for the Cucker–Smale flocking model -/

namespace MathlibExtTest.CuckerSmaleFlockingModel

open WantedExt.Dynamics.CuckerSmaleFlockingModel

-- Positions follow velocities, for every number of agents, weight and coupling strength.
example (N d : ℕ) (ψ : ℝ → ℝ) (lam : ℝ) (x v : Positions N d) :
    (cuckerSmaleVectorField N d ψ lam (x, v)).1 = v := rfl

-- With coupling strength `0`, outside `0 < λ`, no velocity changes.
example (N d : ℕ) (ψ : ℝ → ℝ) (x v : Positions N d) :
    (cuckerSmaleVectorField N d ψ 0 (x, v)).2 = 0 := by
  funext i
  simp [cuckerSmaleVectorField]

-- A single agent, outside `2 ≤ N`, keeps its velocity.
example (d : ℕ) (ψ : ℝ → ℝ) (lam : ℝ) (x v : Positions 1 d) :
    (cuckerSmaleVectorField 1 d ψ lam (x, v)).2 = 0 := by
  funext i
  simp [cuckerSmaleVectorField, Fin.fin_one_eq_zero]

-- The weight `0`, which is not a communication weight, changes no velocity either.
example (N d : ℕ) (lam : ℝ) (x v : Positions N d) :
    (cuckerSmaleVectorField N d (fun _ => 0) lam (x, v)).2 = 0 := by
  funext i
  simp [cuckerSmaleVectorField]

-- The constant weight `1` is a communication weight.
theorem isCommunicationWeight_one : IsCommunicationWeight (fun _ => (1 : ℝ)) :=
  ⟨fun _ _ => one_pos, ⟨1, fun _ _ => le_rfl⟩, fun _ _ _ _ _ => le_rfl,
    (LocallyLipschitz.const (1 : ℝ)).locallyLipschitzOn⟩

-- So the hypotheses of `cuckerSmaleField` can all hold, and its field is
-- `cuckerSmaleVectorField`.
example : (cuckerSmaleField 2 1 le_rfl le_rfl (fun _ => 1) isCommunicationWeight_one 1
    one_pos).1 = cuckerSmaleVectorField 2 1 (fun _ => 1) 1 := rfl

-- With the weight `1`, each velocity moves toward the mean velocity: for two agents and coupling
-- strength `2`, the first agent's velocity changes at the rate `v₁ - v₀`.
example (x v : Positions 2 1) :
    (cuckerSmaleVectorField 2 1 (fun _ => 1) 2 (x, v)).2 0 = v 1 - v 0 := by
  simp only [cuckerSmaleVectorField, Fin.sum_univ_two, one_smul, sub_self, zero_add]
  norm_num

end MathlibExtTest.CuckerSmaleFlockingModel
