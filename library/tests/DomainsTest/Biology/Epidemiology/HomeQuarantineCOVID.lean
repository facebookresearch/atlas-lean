/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HomeQuarantineCOVID

/-!
# Tests for the home-quarantine COVID-19 model

The parameters of the source's Table 1 inside Hubei are admissible, a non-vacuity witness for
`Parameters.IsAdmissible`, and at the initial susceptible level of that table they give
`R_c⁰ = 8.5422…`, which the source reports as 8.5423; there `F - V` has an eigenvalue with
positive real part. With simpler parameters `P₁`: the vector field at a state, the total
population changing only through disease deaths, the next-generation split, `V⁻¹` and `F V⁻¹`
computed directly, `R_c⁰ = 25/12` as the spectral radius of `F V⁻¹`, the decrease of `R_c` in
the diagnosis rates and its independence of `ε_A` when `ρ = 1` and of `ε_I` when `ρ = 0` (the
boundary cases of the strict decrease), the quarantine equilibrium `(30, 900, 0, 0, 0, 0, 0)` of
a population of 930, where `R_c⁰ = 5/8 < 1` while the whole population susceptible would give
`155/8`, and `control_reproduction_number` applied to both parameter sets.
-/

open Matrix Set

namespace DomainsTest.Biology.Epidemiology.HomeQuarantineCOVID

open Domains.Biology.Epidemiology.HomeQuarantineCOVID
open MathlibExt.Biology.Epidemiology

/-! ### The parameters of the source's Table 1 inside Hubei -/

/-- The parameters of Table 1 of the source inside Hubei: `β = 1.0014 × 10⁻⁷`, `θ = 0.16`,
`p = 1/6.2`, `λ = 1/90`, `σ = 1/7`, `ρ = 0.88`, `ε_A = 1/10`, `ε_I = 1/3`, `γ_A = 0.15`,
`γ_I = 0.1`, `γ_D = 0.14`, `d_I = 0.0105` and `d_D = 0.003`. -/
noncomputable def hubei : Parameters where
  β := 10014 / 10 ^ 11
  θ := 16 / 100
  p := 5 / 31
  ℓ := 1 / 90
  σ := 1 / 7
  ρ := 88 / 100
  εA := 1 / 10
  εI := 1 / 3
  γA := 15 / 100
  γI := 1 / 10
  γD := 14 / 100
  dI := 105 / 10000
  dD := 3 / 1000

/-- Non-vacuity of `Parameters.IsAdmissible`: the parameters of Table 1 inside Hubei satisfy
it. -/
theorem hubei_isAdmissible : hubei.IsAdmissible := by
  constructor <;> norm_num [hubei]

/-- At the initial susceptible level `S(0) = 41419000` of Table 1, `R_c⁰ = 8.5422…`, which the
source reports as 8.5423. -/
example : Rc hubei 41419000 = 44429940660987 / 5201171875000 ∧
    85422 / 10000 < Rc hubei 41419000 ∧ Rc hubei 41419000 < 85423 / 10000 := by
  norm_num [Rc, hubei]

/-- `control_reproduction_number` at Table 1 inside Hubei: the spectral radius of `F V⁻¹` is
`R_c⁰ = 8.5422… > 1`, so `F - V` has an eigenvalue with positive real part
(`NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`). -/
example : ∃ μ ∈ spectrum ℂ ((newInfectionMatrix hubei 41419000 - transferMatrix hubei).map
    (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨-, -, -, hF, hV, -, hR, -⟩ :=
    control_reproduction_number hubei hubei_isAdmissible (S₀ := 41419000) (by norm_num)
  rw [NextGenerationMatrix.exists_re_pos_iff_one_lt_R0 hF hV, hR]
  norm_num [Rc, hubei]

/-! ### Simpler parameters -/

/-- The parameters `β = 1/100`, `θ = 1/2`, `p = 1/3`, `λ = 1/90`, `σ = 1/7`, `ρ = 1/2`,
`ε_A = 1/5`, `ε_I = 1/4`, `γ_A = γ_I = γ_D = 1/10`, `d_I = 1/20` and `d_D = 1/50`. -/
noncomputable def P₁ : Parameters where
  β := 1 / 100
  θ := 1 / 2
  p := 1 / 3
  ℓ := 1 / 90
  σ := 1 / 7
  ρ := 1 / 2
  εA := 1 / 5
  εI := 1 / 4
  γA := 1 / 10
  γI := 1 / 10
  γD := 1 / 10
  dI := 1 / 20
  dD := 1 / 50

/-- The parameters `P₁` are admissible. -/
theorem P₁_isAdmissible : P₁.IsAdmissible := by
  constructor <;> norm_num [P₁]

/-! #### The vector field -/

/-- The vector field at the state `(100, 50, 14, 4, 6, 2, 1)`. -/
example : field P₁ ![100, 50, 14, 4, 6, 2, 1] = ![-367 / 9, 295 / 9, 6, -1 / 5, -7 / 5, 103 / 50,
    6 / 5] := by
  funext i
  fin_cases i <;> norm_num [field, P₁]

/-- The total population changes only through disease deaths: the seven rates sum to
`-(d_I I + d_D D)`. -/
example (P : Parameters) (x : Fin 7 → ℝ) : ∑ i, field P x i = -(P.dI * x 4 + P.dD * x 5) := by
  simp only [field, Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-! #### The next-generation matrix -/

/-- The new infections at the susceptible level `100` and infected levels
`(E, A, I) = (14, 4, 6)`. -/
example : newInfections P₁ 100 ![14, 4, 6] = ![8, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [newInfections, P₁]

/-- The other transfers at infected levels `(E, A, I) = (14, 4, 6)`. -/
example : transfers P₁ ![14, 4, 6] = ![2, 1 / 5, 7 / 5] := by
  funext i
  fin_cases i <;> norm_num [transfers, P₁]

/-- `V⁻¹`, checked directly: `V = [[1/7, 0, 0], [-1/14, 3/10, 0], [-1/14, 0, 2/5]]`. -/
theorem transferMatrix_P₁_inv :
    (transferMatrix P₁)⁻¹ = !![7, 0, 0; 5 / 3, 10 / 3, 0; 5 / 4, 0, 5 / 2] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transferMatrix, Matrix.mul_fin_three, Matrix.one_fin_three]
  norm_num [P₁]

/-- `F V⁻¹` at the susceptible level `100`, computed from `V⁻¹`: its only nonzero row is the
first, with `(1, 1)` entry `R_c(100) = 25/12`. -/
example : newInfectionMatrix P₁ 100 * (transferMatrix P₁)⁻¹ =
    !![25 / 12, 5 / 3, 5 / 2; 0, 0, 0; 0, 0, 0] := by
  rw [transferMatrix_P₁_inv, newInfectionMatrix, Matrix.mul_fin_three]
  norm_num [P₁]

/-- The spectral radius of `F V⁻¹` at the susceptible level `100` is `R_c⁰ = 25/12`. -/
example : NextGenerationMatrix.R0 (newInfectionMatrix P₁ 100) (transferMatrix P₁) = 25 / 12 := by
  obtain ⟨-, -, -, -, -, -, hR, -⟩ :=
    control_reproduction_number P₁ P₁_isAdmissible (S₀ := 100) (by norm_num)
  rw [hR]
  norm_num [Rc, P₁]

/-! #### The diagnosis rates -/

/-- Faster diagnosis of asymptomatic cases lowers `R_c(100)`: `15/4`, `25/12` and `65/44` for
`ε_A = 0`, `1/5` and `1`. -/
example : Rc { P₁ with εA := 0 } 100 = 15 / 4 ∧ Rc P₁ 100 = 25 / 12 ∧
    Rc { P₁ with εA := 1 } 100 = 65 / 44 := by
  norm_num [Rc, P₁]

/-- The strict decrease in `ε_A` from `control_reproduction_number`, at the susceptible level
`100`. -/
example : Rc { P₁ with εA := 1 } 100 < Rc { P₁ with εA := 0 } 100 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
    control_reproduction_number P₁ P₁_isAdmissible (S₀ := 100) (by norm_num)
  exact hA (by norm_num) (by norm_num [P₁]) (by norm_num) (by norm_num) (by norm_num)

/-- With `ρ = 1` there are no asymptomatic cases, and `R_c` does not depend on `ε_A`: the strict
decrease in `ε_A` needs `ρ < 1`. -/
example : Rc { P₁ with ρ := 1, εA := 0 } 100 = Rc { P₁ with ρ := 1, εA := 1 } 100 := by
  norm_num [Rc, P₁]

/-- With `ρ = 0` there are no symptomatic cases, and `R_c` does not depend on `ε_I`: the strict
decrease in `ε_I` needs `ρ > 0`. -/
example : Rc { P₁ with ρ := 0, εI := 0 } 100 = Rc { P₁ with ρ := 0, εI := 1 } 100 := by
  norm_num [Rc, P₁]

/-! #### The quarantine equilibrium -/

/-- The quarantine equilibrium of a population of `930` is `(30, 900, 0, 0, 0, 0, 0)`:
`p S = ℓ Q`. -/
example : quarantineEquilibrium P₁ 930 = ![30, 900, 0, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [quarantineEquilibrium, P₁]

/-- `(30, 900, 0, 0, 0, 0, 0)` is an equilibrium of the vector field. -/
example : field P₁ ![30, 900, 0, 0, 0, 0, 0] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, P₁]

/-- A disease-free state with recovered individuals is an equilibrium too, but not the
quarantine equilibrium of its total population `940`, which has no recovered individuals. -/
example : field P₁ ![30, 900, 0, 0, 0, 0, 10] = 0 ∧
    (![30, 900, 0, 0, 0, 0, 10] : Fin 7 → ℝ) ≠ quarantineEquilibrium P₁ 940 := by
  refine ⟨?_, fun h => ?_⟩
  · funext i
    fin_cases i <;> norm_num [field, P₁]
  · have := congrFun h 6
    norm_num [quarantineEquilibrium] at this

/-- `control_reproduction_number` at the quarantine equilibrium of a population of `930`: the
characterization of the quarantine equilibrium, and `R_c⁰ = 5/8 < 1` there, `1/31` of the value
`155/8 > 1` with the whole population susceptible. -/
example : (∀ x : Fin 7 → ℝ,
      (field P₁ x = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ ∑ i, x i = 930) ↔
        x = ![30, 900, 0, 0, 0, 0, 0]) ∧
    Rc P₁ 30 = 5 / 8 ∧ Rc P₁ 930 = 155 / 8 ∧ Rc P₁ 30 = 1 / 31 * Rc P₁ 930 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hq, hR, -⟩ :=
    control_reproduction_number P₁ P₁_isAdmissible (S₀ := 30) (by norm_num)
  have e : quarantineEquilibrium P₁ 930 = ![30, 900, 0, 0, 0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [quarantineEquilibrium, P₁]
  have h30 : Rc P₁ 30 = 5 / 8 := by norm_num [Rc, P₁]
  have h930 : Rc P₁ 930 = 155 / 8 := by norm_num [Rc, P₁]
  refine ⟨fun x => e ▸ hq 930 x, h30, h930, ?_⟩
  have := hR 930
  rw [e, Matrix.cons_val_zero] at this
  rw [this]
  norm_num [P₁]

/-- At the quarantine equilibrium of a population of `930`, `R_c⁰ = 5/8 < 1`, so `F - V` is
Hurwitz (`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one`). -/
example : (newInfectionMatrix P₁ 30 - transferMatrix P₁).IsHurwitz := by
  obtain ⟨-, -, -, hF, hV, -, hR, -⟩ :=
    control_reproduction_number P₁ P₁_isAdmissible (S₀ := 30) (by norm_num)
  rw [NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hF hV, hR]
  norm_num [Rc, P₁]

/-- Stronger quarantine lowers `R_c⁰` at the quarantine equilibrium: with `p = 1` instead of
`1/3`, the susceptible level of a population of `930` is `930/91`, below `30`. -/
example : Rc { P₁ with p := 1 } (quarantineEquilibrium { P₁ with p := 1 } 930 0) <
    Rc { P₁ with p := 1 / 3 } (quarantineEquilibrium { P₁ with p := 1 / 3 } 930 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hpℓ⟩ :=
    control_reproduction_number P₁ P₁_isAdmissible (S₀ := 30) (by norm_num)
  exact (hpℓ 930 (by norm_num)).1 (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Epidemiology.HomeQuarantineCOVID
