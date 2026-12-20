/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BehavioralSusceptibilitySIR
import Domains.Biology.Dynamics.PlanarStability

/-!
# Tests for the SIR model with two behavioral susceptible classes

The vector field at a state and the conservation of the total population; the disease-free
equilibria; `R₀` as the spectral radius of the next-generation matrix, computed exactly and
independent of `p` and `γ`; the eigenvalues `B_ρ - κ` and `-(γ + κ)` of the Jacobian `F - V`,
checked by the trace and the determinant without the next-generation threshold; the sensitivity
indices in each of the three ranges of `ρ`; and `reproduction_number` applied to concrete
parameters (`β₁ = 1/2`, `β₂ = 1/10`, `p = 1/2`, `γ = 1/5`, `κ = 1/4`, `N = 1000`, critical
fraction `(κ - β₂)/(β₁ - β₂) = 3/8`), which shows its hypotheses satisfiable and its
conclusions concrete, including at the boundary `R₀ = 1`.
-/

open Matrix Set

namespace DomainsTest.Biology.Epidemiology.BehavioralSusceptibilitySIR

open Domains.Biology.Epidemiology.BehavioralSusceptibilitySIR
open MathlibExt.Biology.Epidemiology
open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Economics.Consumer (pointElasticity)

/-! ### The vector field and its equilibria -/

/-- The vector field at the state `(500, 400, 50, 50, 0)`, where `Λ = 29/100`. -/
example : field (1 / 2) (1 / 10) (1 / 2) (1 / 5) (1 / 4) 1000 ![500, 400, 50, 50, 0] =
    ![-25, -4, 12, -8, 25] := by
  funext i
  fin_cases i <;> simp [field] <;> norm_num

/-- The total population is conserved: the five rates sum to `0`. -/
example (β₁ β₂ p γ κ N : ℝ) (x : Fin 5 → ℝ) : ∑ i, field β₁ β₂ p γ κ N x i = 0 := by
  simp [field, Fin.sum_univ_five]
  ring

/-- A disease-free state with recovered individuals is an equilibrium too. -/
example : field (1 / 2) (1 / 10) (1 / 2) (1 / 5) (1 / 4) 1000 ![300, 200, 0, 0, 500] = 0 :=
  field_eq_zero_of_infected_eq_zero _ _ _ _ _ _ rfl rfl

/-- `(250, 750, 0, 0, 0)` is the disease-free equilibrium with `ρ = 1/4`. -/
example : dfe (1 / 4) 1000 = ![250, 750, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [dfe] <;> norm_num

/-- A state with a recovered individual is no disease-free equilibrium of the characterization,
though it is an equilibrium. -/
example : ¬ ∃ r ∈ Ioo (0 : ℝ) 1, (![300, 200, 0, 0, 500] : Fin 5 → ℝ) = dfe r 1000 := by
  rintro ⟨r, -, h⟩
  have := congrFun h 4
  simp [dfe] at this

/-! ### The next-generation matrix -/

/-- The new-infection rates at the state `(500, 400, 50, 50, 0)`. -/
example : newInfections (1 / 2) (1 / 10) (1 / 2) 1000 ![500, 400, 50, 50, 0] ![50, 50] =
    ![29 / 2, 29 / 2] := by
  funext i
  fin_cases i <;> simp [newInfections] <;> norm_num

/-- The other transfers at infected levels `(I_s, I_a) = (50, 50)`. -/
example : transfers (1 / 5) (1 / 4) ![50, 50] = ![5 / 2, 45 / 2] := by
  funext i
  fin_cases i <;> simp [transfers] <;> norm_num

/-- The spectral radius of `F V⁻¹` is `R₀ = (ρ β₁ + (1 - ρ) β₂)/κ = 6/5` at `ρ = 1/2`. -/
example : NextGenerationMatrix.R0 (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 2))
    (transferMatrix (1 / 5) (1 / 4)) = 6 / 5 := by
  rw [R0_eq (by norm_num) (by norm_num) (by norm_num)]
  norm_num [R0]

/-- `R₀` does not depend on the symptomatic probability `p` nor on the rate `γ`. -/
example : NextGenerationMatrix.R0 (newInfectionMatrix (1 / 2) (1 / 10) 0 (1 / 2))
    (transferMatrix 0 (1 / 4)) = NextGenerationMatrix.R0
      (newInfectionMatrix (1 / 2) (1 / 10) 1 (1 / 2)) (transferMatrix 3 (1 / 4)) := by
  rw [R0_eq (by norm_num) (by norm_num) (by norm_num), R0_eq (by norm_num) (by norm_num)
    (by norm_num)]

/-! ### The Jacobian of the infected subsystem, without the next-generation threshold -/

/-- `B_ρ - κ` is an eigenvalue of `F - V`: for `ρ = 1/2`, `B_ρ = 3/10` and `κ = 1/4`, the root
`1/20 > 0` of the characteristic polynomial, so the disease-free equilibrium is linearly
unstable, as `R₀ = 6/5 > 1` says. -/
example : ((1 / 20 : ℝ) : ℂ) ∈ spectrum ℂ
    ((newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 2) - transferMatrix (1 / 5) (1 / 4)).map
      (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [newInfectionMatrix, transferMatrix]
  norm_num

/-- `-(γ + κ)` is the other eigenvalue of `F - V`. -/
example : ((-(9 / 20) : ℝ) : ℂ) ∈ spectrum ℂ
    ((newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 2) - transferMatrix (1 / 5) (1 / 4)).map
      (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [newInfectionMatrix, transferMatrix]
  norm_num

/-- For `ρ = 1/4`, `B_ρ = 1/5 < κ = 1/4`: the trace `-1/2` is negative and the determinant
`9/400` positive, so `F - V` is Hurwitz by the planar Routh–Hurwitz criterion. -/
example : (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 4) -
    transferMatrix (1 / 5) (1 / 4)).IsHurwitz := by
  rw [isHurwitz_iff_trace_neg_and_det_pos, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [newInfectionMatrix, transferMatrix]
  norm_num

/-! ### The sensitivity indices -/

/-- At `β₁ = 2`, `β₂ = 1`, `κ = 1` and `ρ = 1/4 < β₂/(β₁ + β₂) = 1/3`:
`Υ_ρ = 1/5 < Υ_{β₁} = 2/5 < Υ_{β₂} = 3/5`. -/
example : pointElasticity (fun r => R0 2 1 1 r) (1 / 4) = 1 / 5 ∧
    pointElasticity (fun b => R0 b 1 1 (1 / 4)) 2 = 2 / 5 ∧
    pointElasticity (fun b => R0 2 b 1 (1 / 4)) 1 = 3 / 5 := by
  rw [pointElasticity_rho one_pos, pointElasticity_beta₁ one_pos, pointElasticity_beta₂ one_pos]
  norm_num

/-- At `ρ = 2/5`, between `1/3` and `β₂/β₁ = 1/2`: `Υ_ρ = 2/7 < Υ_{β₂} = 3/7 < Υ_{β₁} = 4/7`. -/
example : pointElasticity (fun r => R0 2 1 1 r) (2 / 5) = 2 / 7 ∧
    pointElasticity (fun b => R0 b 1 1 (2 / 5)) 2 = 4 / 7 ∧
    pointElasticity (fun b => R0 2 b 1 (2 / 5)) 1 = 3 / 7 := by
  rw [pointElasticity_rho one_pos, pointElasticity_beta₁ one_pos, pointElasticity_beta₂ one_pos]
  norm_num

/-- At `ρ = 3/4 > 1/2`: `Υ_{β₂} = 1/7 < Υ_ρ = 3/7 < Υ_{β₁} = 6/7`. -/
example : pointElasticity (fun r => R0 2 1 1 r) (3 / 4) = 3 / 7 ∧
    pointElasticity (fun b => R0 b 1 1 (3 / 4)) 2 = 6 / 7 ∧
    pointElasticity (fun b => R0 2 b 1 (3 / 4)) 1 = 1 / 7 := by
  rw [pointElasticity_rho one_pos, pointElasticity_beta₁ one_pos, pointElasticity_beta₂ one_pos]
  norm_num

/-! ### The main theorem on concrete parameters -/

/-- Non-vacuity of `reproduction_number`: its hypotheses hold for `β₁ = 1/2`, `β₂ = 1/10`,
`p = 1/2`, `γ = 1/5`, `κ = 1/4`, `N = 1000` and `ρ = 1/4`. There `β₂ < min β₁ κ`, and
`ρ = 1/4` lies below the critical fraction `(κ - β₂)/(β₁ - β₂) = 3/8`, so the disease-free
equilibrium is linearly stable, `R₀ = 4/5 < 1`, and `(250, 750, 0, 0, 0)` is a disease-free
equilibrium. -/
example :
    (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 4) -
        transferMatrix (1 / 5) (1 / 4)).IsHurwitz ∧
      NextGenerationMatrix.R0 (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 4))
        (transferMatrix (1 / 5) (1 / 4)) = 4 / 5 ∧
      field (1 / 2) (1 / 10) (1 / 2) (1 / 5) (1 / 4) 1000 ![250, 750, 0, 0, 0] = 0 := by
  obtain ⟨hdfe, -, -, -, hR, -, -, -, -, -, hP, -, -, -, -⟩ :=
    reproduction_number (β₁ := 1 / 2) (β₂ := 1 / 10) (p := 1 / 2) (γ := 1 / 5) (κ := 1 / 4)
      (N := 1000) (ρ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(hP (by norm_num)).2 (by norm_num), by rw [hR]; norm_num [R0], ?_⟩
  have e : dfe (1 / 4) 1000 = ![250, 750, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [dfe] <;> norm_num
  exact ((hdfe _).2 ⟨1 / 4, by norm_num, e.symm⟩).1

/-- At `ρ = 1/2`, above the critical fraction `3/8`, the same parameters give a linearly
unstable disease-free equilibrium, and since `β₂ = 1/10 < κ`, `F - V` is not Hurwitz. -/
example :
    (∃ μ ∈ spectrum ℂ ((newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 2) -
        transferMatrix (1 / 5) (1 / 4)).map (algebraMap ℝ ℂ)), 0 < μ.re) ∧
      ¬ (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (1 / 2) -
        transferMatrix (1 / 5) (1 / 4)).IsHurwitz := by
  obtain ⟨-, -, -, -, -, -, -, -, hRe, -, hP, -, -, -, -⟩ :=
    reproduction_number (β₁ := 1 / 2) (β₂ := 1 / 10) (p := 1 / 2) (γ := 1 / 5) (κ := 1 / 4)
      (N := 1000) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hRe.2 (by norm_num), fun h => ?_⟩
  have := (hP (by norm_num)).1 h
  norm_num at this

/-- At the boundary `R₀ = 1` (`ρ = 3/8`, `B_ρ = κ`), `F - V` is neither Hurwitz nor has an
eigenvalue with positive real part: the disease-free equilibrium is neither linearly stable nor
linearly unstable. -/
example :
    ¬ (newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (3 / 8) -
        transferMatrix (1 / 5) (1 / 4)).IsHurwitz ∧
      ¬ ∃ μ ∈ spectrum ℂ ((newInfectionMatrix (1 / 2) (1 / 10) (1 / 2) (3 / 8) -
        transferMatrix (1 / 5) (1 / 4)).map (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨-, -, -, -, -, -, hH, -, hRe, -, -, -, -, -, -⟩ :=
    reproduction_number (β₁ := 1 / 2) (β₂ := 1 / 10) (p := 1 / 2) (γ := 1 / 5) (κ := 1 / 4)
      (N := 1000) (ρ := 3 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hH, hRe]
  norm_num

/-- With `β₂ = 1/2 ≥ κ = 1/4` (and `β₁ = 1`), the disease-free equilibrium is linearly unstable,
here at `ρ = 9/10`. -/
example : ∃ μ ∈ spectrum ℂ ((newInfectionMatrix 1 (1 / 2) (1 / 2) (9 / 10) -
    transferMatrix (1 / 5) (1 / 4)).map (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hU, -, -, -, -, -⟩ :=
    reproduction_number (β₁ := 1) (β₂ := 1 / 2) (p := 1 / 2) (γ := 1 / 5) (κ := 1 / 4)
      (N := 1000) (ρ := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hU (by norm_num)

/-- With `β₁ = 1/5 < κ = 1/4`, the disease-free equilibrium is linearly stable, here at
`ρ = 99/100`. -/
example : (newInfectionMatrix (1 / 5) (1 / 10) (1 / 2) (99 / 100) -
    transferMatrix (1 / 5) (1 / 4)).IsHurwitz := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hS, -, -, -⟩ :=
    reproduction_number (β₁ := 1 / 5) (β₂ := 1 / 10) (p := 1 / 2) (γ := 1 / 5) (κ := 1 / 4)
      (N := 1000) (ρ := 99 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hS (by norm_num)

/-- The order of the sensitivity indices from `reproduction_number`, at `β₁ = 2`, `β₂ = 1`,
`κ = 1` and `ρ = 3/4 > β₂/β₁`: `Υ_{β₂} < Υ_ρ < Υ_{β₁}`. -/
example : pointElasticity (fun b => R0 2 b 1 (3 / 4)) 1 <
      pointElasticity (fun r => R0 2 1 1 r) (3 / 4) ∧
    pointElasticity (fun r => R0 2 1 1 r) (3 / 4) <
      pointElasticity (fun b => R0 b 1 1 (3 / 4)) 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ :=
    reproduction_number (β₁ := 2) (β₂ := 1) (p := 1 / 2) (γ := 1 / 5) (κ := 1)
      (N := 1000) (ρ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hc (by norm_num)

end DomainsTest.Biology.Epidemiology.BehavioralSusceptibilitySIR
