/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoVCom9DiseaseFreeStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted
open WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted.Params

private def sample : Params where
  Λ := 2
  μ := 1
  φ := 0
  α₁ := 0
  α₂ := 0
  α₃ := 0
  β₁ := 0
  β₂ := 0
  β₃ := 0
  ε₁ := 0
  ε₂ := 0
  γ₁ := 0
  γ₂ := 0
  υ₁ := 0
  υ₂ := 0
  ρ₁ := 0
  ρ₂ := 0
  ρ₃ := 0
  η := 0
  κ₁ := 0
  κ₂ := 0
  κ₃ := 0
  δ₁ := 0
  δ₂ := 0
  d₁ := 0
  d₂ := 0
  d₃ := 0
  d₄ := 0
  d₅ := 0
  d₆ := 0
  d₇ := 0
  τ := 0

private theorem sample_admissible : sample.Admissible := by
  constructor <;> norm_num [sample]

-- The zero state is on the excluded boundary; the equilibrium has positive population.
example : (0 : Fin 9 → ℝ) ∉ sample.OmegaPositive := by simp [OmegaPositive]

example : sample.diseaseFree ∈ sample.OmegaPositive := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num [sample, diseaseFree]
  · norm_num [diseaseFree, sample, Fin.sum_univ_succ]
  · norm_num [diseaseFree, sample, Fin.sum_univ_succ]

-- Zero contact is allowed, and the closed form gives zero, not an indeterminate value.
example : sample.R0 = 0 := by
  rw [(r0_formula_and_diseaseFree_threshold sample sample_admissible).1]
  norm_num [R0Formula, sample]

-- A nonzero progression rate contributes even when all six relative weights vanish.
private def progression : Params := { sample with φ := 1, ε₁ := 1, γ₂ := 1 }

example : progression.R0 = 1 / 4 := by
  have h : progression.Admissible := by constructor <;> norm_num [progression, sample]
  rw [(r0_formula_and_diseaseFree_threshold progression h).1]
  norm_num [R0Formula, Theta, Delta, piE, piI, piQ, piP, piH, piC, piF, progression, sample]
