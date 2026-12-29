/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CoxianIncubationSEIR
import Mathlib.Tactic.NormNum

/-!
# Tests for the SEIR model with Coxian-distributed incubation
-/

namespace DomainsTest.Biology.Epidemiology.CoxianIncubationSEIR

open Finset
open Domains.Biology.Epidemiology.CoxianIncubationSEIR

-- One incubation stage, the SEIR model: `β = 2`, `γ = μ = λ = 1`.
noncomputable def seir (β : ℝ) : Params 1 where
  β := β
  γ := 1
  μ := 1
  rate := fun _ => 1
  prob := fun _ => 1
  rate_pos := fun _ => one_pos
  γ_pos := one_pos
  μ_nonneg := zero_le_one
  prob_zero := rfl

-- For one stage the product formula is `R₀ = β λ / ((γ + μ) (λ + μ))`.
example : reproductionNumber (seir 2) = 1 / 2 := by
  rw [reproductionNumber_eq _ (by norm_num [seir]) fun _ => by norm_num [seir]]
  simp [incubationSurvival, seir]
  norm_num

-- Two stages, `E_2` then `E_1`, leaving `E_2` for `I` with probability `1 / 2`, with exit rates
-- `λ_1 = 1`, `λ_2 = 3`, `β = 4`, `γ = μ = 1`:
-- `R₀ = 4 / 2 · (1 / 2 · 3 / 4 + 1 / 2 · 3 / 4 · 1 / 2) = 9 / 8`.
noncomputable def coxian : Params 2 where
  β := 4
  γ := 1
  μ := 1
  rate := ![1, 3]
  prob := ![1, 1 / 2]
  rate_pos := by
    intro i
    fin_cases i <;> norm_num
  γ_pos := one_pos
  μ_nonneg := zero_le_one
  prob_zero := rfl

example : reproductionNumber coxian = 9 / 8 := by
  rw [reproductionNumber_eq _ (by norm_num [coxian]) fun i => by
    fin_cases i <;> norm_num [coxian]]
  simp [incubationSurvival, coxian, Fin.sum_univ_two, show Ioi (1 : Fin 2) = ∅ by decide,
    show Ici (1 : Fin 2) = {1} by decide]
  norm_num

-- The disease-free state is an equilibrium in `Ω`.
example : vectorField coxian (diseaseFree 2) = 0 ∧ diseaseFree 2 ∈ simplex 2 :=
  ⟨vectorField_diseaseFree coxian, diseaseFree_mem_simplex⟩

-- Above the threshold there is exactly one endemic equilibrium.
example : ∃! x, IsEndemicEquilibrium coxian x := by
  refine existsUnique_isEndemicEquilibrium coxian (by norm_num [coxian]) (by norm_num [coxian])
    (fun i => by fin_cases i <;> norm_num [coxian]) ?_
  rw [reproductionNumber_eq _ (by norm_num [coxian]) fun i => by
    fin_cases i <;> norm_num [coxian]]
  simp [incubationSurvival, coxian, Fin.sum_univ_two, show Ioi (1 : Fin 2) = ∅ by decide,
    show Ici (1 : Fin 2) = {1} by decide]
  norm_num

-- For `β = 2` the SEIR model is below the threshold and has no endemic equilibrium.
example (x : State 1) : ¬ IsEndemicEquilibrium (seir 2) x := by
  refine not_isEndemicEquilibrium _ (by norm_num [seir]) (fun _ => by norm_num [seir]) ?_ x
  rw [reproductionNumber_eq _ (by norm_num [seir]) fun _ => by norm_num [seir]]
  simp [incubationSurvival, seir]
  norm_num

end DomainsTest.Biology.Epidemiology.CoxianIncubationSEIR
