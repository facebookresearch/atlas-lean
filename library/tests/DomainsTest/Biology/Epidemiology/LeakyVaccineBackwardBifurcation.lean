/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

/-!
# Tests for the leaky-vaccine COVID-19 model

Concrete checks of `Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation`, computed by
unfolding the definitions:

* `P₁`, whose 23 parameters take pairwise-distinct values, none equal to `1`: it is admissible,
  and its exit rates, the total population, infectious load and force of infection at the
  state `x₁` (eight pairwise-distinct entries), every entry of its field at `x₁`, its
  disease-free state, `R₀`, its new-infection shares and infectivities, every entry of `F`,
  `V`, `C` and `D`, one entry of each block of its Jacobian (two of `F - V`), and its values
  of `unvaccinatedInfectiousness`, `isolationShare`, `recoveryShare`, `infectedResidence`,
  `endemicForce` and `endemicSusceptible` are evaluated;
* `Pzero` and `Pone`, admissible parameter sets at the boundary of every range of
  `Params.Valid`, the admissible `P₁` with `Λ = 1/2`, and 26 parameter sets that each break
  exactly one condition of `Params.Valid`;
* `P₂`, which is `P₁` with `ρ = 1`, `ω = φ = 0` and `β = 10`: every entry of its endemic state,
  which is an equilibrium of its field;
* `bistableParams`: its `R₀ = 1613/2196`, and the field vanishing at `lowerEndemicState` and
  `upperEndemicState`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcation

open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation Matrix

/-- **Test parameters with distinct values.** `Λ = 3`, `μ = 1/5`, `σ = 2`, `ρ = 1/3`,
`ω = 3/4`, `φ = 1/4`, `β = 5`, `ν = 2/5`, `ν₁ = 3/5`, `κ = 4/5`, `η = 1/6`, `ϕ = 1/7`,
`θ = 1/8`, `θ₁ = 1/9`, `ε = 1/10`, `ε₁ = 1/11`, `γ₁ = 1/12`, `γ₂ = 1/13`, `γ₃ = 1/14`,
`γ₄ = 1/15`, `γ₅ = 1/16`, `δ = 1/17`, `δ₁ = 1/18`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (11) (an instance of that
model). -/
noncomputable def P₁ : Params where
  Λ := 3
  μ := 1 / 5
  σ := 2
  ρ := 1 / 3
  ω := 3 / 4
  φ := 1 / 4
  β := 5
  ν := 2 / 5
  ν₁ := 3 / 5
  κ := 4 / 5
  η := 1 / 6
  ϕ := 1 / 7
  θ := 1 / 8
  θ₁ := 1 / 9
  ε := 1 / 10
  ε₁ := 1 / 11
  γ₁ := 1 / 12
  γ₂ := 1 / 13
  γ₃ := 1 / 14
  γ₄ := 1 / 15
  γ₅ := 1 / 16
  δ := 1 / 17
  δ₁ := 1 / 18

/-- **A perfect, durable vaccine.** `P₁` with `ρ = 1`, `ω = φ = 0` and `β = 10`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Remark 3.3 (the case
`ρ = 1`, `ω = 0`). -/
noncomputable def P₂ : Params := { P₁ with ρ := 1, ω := 0, φ := 0, β := 10 }

/-- **Lower boundary parameters.** `Λ = 3`, `μ = 1/5`, and `σ`, `ρ`, `ω`, `φ`, `β`, `ν`, `ν₁`,
`κ`, `η`, `ϕ`, `θ`, `θ₁`, `ε`, `ε₁`, `γ₁`, …, `γ₅`, `δ` and `δ₁` all `0`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Table 1. -/
noncomputable def Pzero : Params where
  Λ := 3
  μ := 1 / 5
  σ := 0
  ρ := 0
  ω := 0
  φ := 0
  β := 0
  ν := 0
  ν₁ := 0
  κ := 0
  η := 0
  ϕ := 0
  θ := 0
  θ₁ := 0
  ε := 0
  ε₁ := 0
  γ₁ := 0
  γ₂ := 0
  γ₃ := 0
  γ₄ := 0
  γ₅ := 0
  δ := 0
  δ₁ := 0

/-- **Upper boundary parameters.** `P₁` with `ρ = η = ϕ = 1` and `φ = ω = 3/4`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Table 1. -/
noncomputable def Pone : Params := { P₁ with ρ := 1, η := 1, ϕ := 1, φ := 3 / 4 }

/-- **Test state with distinct entries.**
`(A, I, A₁, I₁ | S, V, Q, R) = (1/2, 1/3, 1/4, 2/7 | 5/2, 7/3, 3/8, 4/9)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 2, Eq. (11) (a state of that
model). -/
noncomputable def x₁ : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![1 / 2, 1 / 3, 1 / 4, 2 / 7] ![5 / 2, 7 / 3, 3 / 8, 4 / 9]

/-! ### Admissible parameters -/

example : P₁.Valid := by constructor <;> norm_num [P₁]
example : P₂.Valid := by constructor <;> norm_num [P₂, P₁]
example : Pzero.Valid := by constructor <;> norm_num [Pzero]
example : Pone.Valid := by constructor <;> norm_num [Pone, P₁]
example : Params.Valid { P₁ with Λ := 1 / 2 } := by constructor <;> norm_num [P₁]
example : ¬ Params.Valid { P₁ with Λ := 0 } := fun h => by
  have := h.Λ_pos
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with μ := 0 } := fun h => by
  have := h.μ_pos
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with σ := -1 } := fun h => by
  have := h.σ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ρ := -1 } := fun h => by
  have := h.ρ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ρ := 2 } := fun h => by
  have := h.ρ_le_one
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with φ := -1 } := fun h => by
  have := h.φ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with φ := 1 } := fun h => by
  have := h.φ_le_ω
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with β := -1 } := fun h => by
  have := h.β_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ν := -1 } := fun h => by
  have := h.ν_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ν₁ := -1 } := fun h => by
  have := h.ν₁_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with κ := -1 } := fun h => by
  have := h.κ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with η := -1 } := fun h => by
  have := h.η_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with η := 2 } := fun h => by
  have := h.η_le_one
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ϕ := -1 } := fun h => by
  have := h.ϕ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ϕ := 2 } := fun h => by
  have := h.ϕ_le_one
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with θ := -1 } := fun h => by
  have := h.θ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with θ₁ := -1 } := fun h => by
  have := h.θ₁_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ε := -1 } := fun h => by
  have := h.ε_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with ε₁ := -1 } := fun h => by
  have := h.ε₁_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with γ₁ := -1 } := fun h => by
  have := h.γ₁_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with γ₂ := -1 } := fun h => by
  have := h.γ₂_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with γ₃ := -1 } := fun h => by
  have := h.γ₃_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with γ₄ := -1 } := fun h => by
  have := h.γ₄_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with γ₅ := -1 } := fun h => by
  have := h.γ₅_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with δ := -1 } := fun h => by
  have := h.δ_nonneg
  norm_num [P₁] at this
example : ¬ Params.Valid { P₁ with δ₁ := -1 } := fun h => by
  have := h.δ₁_nonneg
  norm_num [P₁] at this

/-! ### Exit rates, force of infection and field -/

example : P₁.k₁ = 49 / 120 := by norm_num [Params.k₁, P₁]
example : P₁.k₂ = 963 / 2210 := by norm_num [Params.k₂, P₁]
example : P₁.k₃ = 17 / 45 := by norm_num [Params.k₃, P₁]
example : P₁.k₄ = 3239 / 7920 := by norm_num [Params.k₄, P₁]
example : P₁.k₅ = 393 / 1190 := by norm_num [Params.k₅, P₁]
example : totalPopulation x₁ = 3539 / 504 := by
  norm_num [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, x₁]
example : infectiousLoad P₁ x₁ = 383 / 420 := by norm_num [infectiousLoad, x₁, P₁]
example : forceOfInfection P₁ x₁ = 2298 / 3539 := by
  norm_num [forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁]
example : field P₁ x₁ (.inl 0) = 56389 / 849360 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inl 1) = 4722178 / 3910595 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inl 2) = 31757 / 637020 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inl 3) = 73471259 / 98101080 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inr 0) = -255587 / 63702 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inr 1) = 596486 / 159255 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inr 2) = 1213 / 47124 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

example : field P₁ x₁ (.inr 3) = -19237 / 65520 := by
  norm_num [field, forceOfInfection, infectiousLoad, totalPopulation, Fintype.sum_sum_type,
      Fin.sum_univ_four, x₁, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

/-! ### Disease-free state, reproduction number and Jacobian blocks -/

example : dfe P₁ = Sum.elim (0 : Fin 4 → ℝ) ![15 / 11, 150 / 11, 0, 0] := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [dfe, P₁]
example : reproductionNumber P₁ = 575501756155 / 85742506773 := by
  norm_num [reproductionNumber, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : newInfectionShares P₁ = ![1 / 66, 5 / 66, 20 / 231, 40 / 77] := by
  funext i
  fin_cases i <;> norm_num [newInfectionShares, P₁]
example : infectivity P₁ = ![2 / 5, 1, 3 / 5, 4 / 5] := by
  funext i
  fin_cases i <;> norm_num [infectivity, P₁]
example : newInfections P₁ = !![1 / 33, 5 / 66, 1 / 22, 2 / 33;
    5 / 33, 25 / 66, 5 / 22, 10 / 33;
    40 / 231, 100 / 231, 20 / 77, 80 / 231;
    80 / 77, 200 / 77, 120 / 77, 160 / 77] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [newInfections, newInfectionShares, infectivity, vecMulVec_apply, P₁]
example : transitions P₁ = diagonal ![49 / 120, 963 / 2210, 17 / 45, 3239 / 7920] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transitions, P₁, Params.k₁, Params.k₂, Params.k₃,
      Params.k₄, Params.k₅]
example : couplingBlock P₁ = !![-2 / 11, -5 / 11, -3 / 11, -4 / 11;
    -40 / 33, -100 / 33, -20 / 11, -80 / 33;
    1 / 8, 1 / 10, 1 / 9, 1 / 11;
    1 / 12, 1 / 13, 1 / 15, 1 / 16] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [couplingBlock, infectivity, P₁]
example : uninfectedBlock P₁ = !![-11 / 5, 0, 0, 1 / 4;
    2, -1 / 5, 0, 1 / 2;
    0, 0, -393 / 1190, 0;
    0, 0, 1 / 14, -19 / 20] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [uninfectedBlock, P₁, Params.k₁, Params.k₂, Params.k₃,
      Params.k₄, Params.k₅]
example : dfeJacobian P₁ (.inl 0) (.inl 1) = 5 / 66 := by
  norm_num [dfeJacobian, newInfections, newInfectionShares, infectivity, transitions,
    vecMulVec_apply, P₁]
example : dfeJacobian P₁ (.inl 1) (.inl 1) = 25 / 66 - 963 / 2210 := by
  norm_num [dfeJacobian, newInfections, newInfectionShares, infectivity, transitions,
    vecMulVec_apply, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : dfeJacobian P₁ (.inl 1) (.inr 0) = 0 := by norm_num [dfeJacobian]
example : dfeJacobian P₁ (.inr 0) (.inl 1) = -5 / 11 := by
  norm_num [dfeJacobian, couplingBlock, infectivity, P₁]
example : dfeJacobian P₁ (.inr 1) (.inr 3) = 1 / 2 := by
  norm_num [dfeJacobian, uninfectedBlock, P₁]

/-! ### The endemic state -/

example : unvaccinatedInfectiousness P₁ = 293837 / 141561 := by
  norm_num [unvaccinatedInfectiousness, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : isolationShare P₁ = 34295 / 141561 := by
  norm_num [isolationShare, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : recoveryShare P₁ = 12991595 / 55633473 := by
  norm_num [recoveryShare, isolationShare, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄,
      Params.k₅]
example : infectedResidence P₁ = 33553070 / 7947639 := by
  norm_num [infectedResidence, recoveryShare, isolationShare, P₁, Params.k₁, Params.k₂, Params.k₃,
      Params.k₄, Params.k₅]
example : endemicForce P₁ = 96237692503563 / 6466364426935 := by
  norm_num [endemicForce, reproductionNumber, infectedResidence, recoveryShare, isolationShare,
    P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : endemicSusceptible P₁ = 3879818656161 / 22092738848564 := by
  norm_num [endemicSusceptible, endemicForce, reproductionNumber, infectedResidence,
    recoveryShare, isolationShare, P₁, Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : endemicState P₂ = Sum.elim ![383160852 / 610787009, 11760909485 / 4001278161, 0, 0]
      ![8289582 / 12465041, 82895820 / 12465041, 94736439410 / 84026841381,
          1055528118965 / 588187889667] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [endemicState, endemicSusceptible, endemicForce, reproductionNumber,
      infectedResidence, recoveryShare, isolationShare, P₂, P₁, Params.k₁, Params.k₂, Params.k₃,
          Params.k₄, Params.k₅]
example : field P₂ (Sum.elim ![383160852 / 610787009, 11760909485 / 4001278161, 0, 0]
      ![8289582 / 12465041, 82895820 / 12465041, 94736439410 / 84026841381,
          1055528118965 / 588187889667]) = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [field, forceOfInfection, infectiousLoad,
      totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, P₂, P₁, Params.k₁, Params.k₂,
      Params.k₃, Params.k₄, Params.k₅]

/-! ### Two endemic equilibria below the threshold -/

example : reproductionNumber bistableParams = 1613 / 2196 := by
  norm_num [reproductionNumber, bistableParams, Params.k₁, Params.k₂, Params.k₃, Params.k₄,
      Params.k₅]
example : field bistableParams lowerEndemicState = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [field, forceOfInfection, infectiousLoad,
      totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, lowerEndemicState, bistableParams,
      Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]
example : field bistableParams upperEndemicState = 0 := by
  funext i
  rcases i with i | i <;> fin_cases i <;> norm_num [field, forceOfInfection, infectiousLoad,
      totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, upperEndemicState, bistableParams,
      Params.k₁, Params.k₂, Params.k₃, Params.k₄, Params.k₅]

end DomainsTest.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
