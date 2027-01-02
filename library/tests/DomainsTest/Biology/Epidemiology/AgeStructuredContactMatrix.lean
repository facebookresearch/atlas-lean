/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AgeStructuredContactMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for age-structured contact matrices

A reciprocal two-group model exercises the force of infection inside the SEIR field, the Jacobian
at the disease-free equilibrium, the block form `F V⁻¹ = [[K, K], [0, 0]]` with a concrete `K`,
the reciprocal entry formula and the row scaling of `K` at other susceptible numbers. A model
with uniform susceptibility and infectious duration checks the similarity `K ∼ q σ D C` and the
threshold `R₀ = 2 q < 1`, and a model with an empty age group shows that the uniform formula
`R₀ = q σ D ρ(C)` needs every population to be nonzero.

Sources: K. T. Eames, N. L. Tilston, E. Brooks-Pollock and W. J. Edmunds, PLoS Computational
Biology 8 (2012), e1002425, Methods, “Dynamic Disease Model”; M. Baguelin, S. Flasche,
A. Camacho, N. Demiris, E. Miller and W. J. Edmunds, PLoS Medicine 10 (2013), e1001527, Methods
and Eq. (4).
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredContactMatrix

open Matrix
open Domains.Biology.Epidemiology.AgeStructuredContactMatrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-! ### A reciprocal two-group model -/

/-- Populations `N = (1, 2)`, contacts `c = [[2, 1], [1/2, 3]]` (reciprocal:
`N₀ c₀₁ = 1 = N₁ c₁₀`), susceptibilities `σ = (1, 1/2)`, infectious durations `D = (1, 2)` and
latent rate `ν = 1`. -/
private noncomputable def twoGroup : Model (Fin 2) where
  population := ![1, 2]
  contact := !![2, 1; 1 / 2, 3]
  susceptibility := ![1, 1 / 2]
  infectiousDuration := ![1, 2]
  latentRate := 1

private theorem twoGroup_admissible : twoGroup.IsAdmissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [twoGroup]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [twoGroup]
  · intro i; fin_cases i <;> norm_num [twoGroup]
  · intro i; fin_cases i <;> norm_num [twoGroup]
  · norm_num [twoGroup]

private theorem twoGroup_reciprocal : twoGroup.IsReciprocal := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [twoGroup]

/-- The next-generation matrix at `q = 1`: `Kᵢⱼ = σᵢ cᵢⱼ (Nᵢ / Nⱼ) Dⱼ`. -/
private theorem twoGroup_K : twoGroup.nextGenerationMatrix 1 = !![2, 1; 1 / 2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Model.nextGenerationMatrix, twoGroup]

/-- The force of infection drives the exposed compartment: with infectious numbers `I = (1, 2)`,
`λ₀ = σ₀ (c₀₀ I₀ / N₀ + c₀₁ I₁ / N₁) = 3`, so at `S = (1, 2)` and `E = 0`, `E₀' = λ₀ S₀ = 3`. -/
example :
    twoGroup.field 1 (Sum.elim (Sum.elim 0 ![1, 2]) ![1, 2]) (Sum.inl (Sum.inl 0)) = 3 := by
  norm_num [Model.field, Model.forceOfInfection, twoGroup, Fin.sum_univ_two]

/-- The Jacobian at the disease-free equilibrium has the new-infection rate
`q σ₀ c₀₁ N₀ / N₁ = 1/2` in its exposed/infectious entry and `-1/2` in its susceptible/infectious
entry. -/
example : twoGroup.jacobian 1 twoGroup.population (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 1)) =
      1 / 2 ∧
    twoGroup.jacobian 1 twoGroup.population (Sum.inr 0) (Sum.inl (Sum.inr 1)) = -(1 / 2) := by
  constructor <;>
    norm_num [Model.jacobian, Model.newInfectionMatrix, Model.transitionMatrix,
      Model.infectionRate, twoGroup]

example : HasFDerivAt (twoGroup.field 1)
    (LinearMap.toContinuousLinearMap (toLin' (twoGroup.jacobian 1 twoGroup.population)))
    twoGroup.dfe :=
  (age_structured_force_of_infection_and_next_generation_matrix twoGroup 1 zero_le_one
    twoGroup_admissible twoGroup_reciprocal).2.1

/-- The reciprocal entry formula `Kᵢⱼ = q σᵢ cⱼᵢ Dⱼ`: `K₀₁ = σ₀ c₁₀ D₁ = 1` and
`K₁₀ = σ₁ c₀₁ D₀ = 1/2`. -/
example : twoGroup.nextGenerationMatrix 1 0 1 =
      1 * twoGroup.susceptibility 0 * twoGroup.contact 1 0 * twoGroup.infectiousDuration 1 ∧
    twoGroup.nextGenerationMatrix 1 1 0 =
      1 * twoGroup.susceptibility 1 * twoGroup.contact 0 1 * twoGroup.infectiousDuration 0 :=
  have h := (age_structured_force_of_infection_and_next_generation_matrix twoGroup 1 zero_le_one
    twoGroup_admissible twoGroup_reciprocal).2.2.2.2.2.2.2.1
  ⟨h 0 1, h 1 0⟩

/-- `V⁻¹ = [[ν⁻¹ 1, 0], [diag(D), diag(D)]]` with `ν = 1` and `D = (1, 2)`. -/
example : twoGroup.transitionMatrix⁻¹ =
    fromBlocks 1 0 (diagonal ![1, 2]) (diagonal ![1, 2]) := by
  rw [twoGroup.transitionMatrix_inv (by norm_num [twoGroup]) (by
    intro i; fin_cases i <;> norm_num [twoGroup])]
  norm_num [twoGroup]

/-- The concrete next-generation matrix of the SEIR model: `F V⁻¹ = [[K, K], [0, 0]]`. -/
private theorem twoGroup_FVinv : twoGroup.newInfectionMatrix 1 twoGroup.population *
    twoGroup.transitionMatrix⁻¹ = fromBlocks !![2, 1; 1 / 2, 3] !![2, 1; 1 / 2, 3] 0 0 := by
  rw [(age_structured_force_of_infection_and_next_generation_matrix twoGroup 1 zero_le_one
    twoGroup_admissible twoGroup_reciprocal).2.2.2.2.1, twoGroup_K]

/-- A newly exposed individual and an infectious one of group `1` produce the same expected
number `K₀₁ = 1` of group-`0` infections, and no column of `F V⁻¹` has an entry in an infectious
row. -/
example : (twoGroup.newInfectionMatrix 1 twoGroup.population * twoGroup.transitionMatrix⁻¹)
      (Sum.inl 0) (Sum.inl 1) = 1 ∧
    (twoGroup.newInfectionMatrix 1 twoGroup.population * twoGroup.transitionMatrix⁻¹)
      (Sum.inl 0) (Sum.inr 1) = 1 ∧
    ∀ (i : Fin 2) (b : Fin 2 ⊕ Fin 2),
      (twoGroup.newInfectionMatrix 1 twoGroup.population * twoGroup.transitionMatrix⁻¹)
        (Sum.inr i) b = 0 := by
  rw [twoGroup_FVinv]
  refine ⟨by simp, by simp, fun i b => ?_⟩
  rcases b with j | j <;> simp

/-- `R₀ = ρ(F V⁻¹) = ρ(K)` for the concrete `K`. -/
example : twoGroup.reproductionNumber 1 =
    (spectralRadius ℂ ((!![2, 1; 1 / 2, 3] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ))).toReal := by
  rw [(age_structured_force_of_infection_and_next_generation_matrix twoGroup 1 zero_le_one
    twoGroup_admissible twoGroup_reciprocal).2.2.2.2.2.1, twoGroup_K]

/-- The row scaling is derived from the Jacobian: at `S = (1/2, 2)`, `S / N = (1/2, 1)`, the
new-infection rates `q σᵢ cᵢⱼ Sᵢ / Nⱼ` are the rates at `N` with row `0` halved, and
`F_S V⁻¹ = [[diag(S / N) K, diag(S / N) K], [0, 0]]` with `diag(S / N) K = [[1, 1/2], [1/2, 3]]`. -/
example : twoGroup.infectionRate 1 ![1 / 2, 2] =
      diagonal ![1 / 2, 1] * twoGroup.infectionRate 1 twoGroup.population ∧
    twoGroup.newInfectionMatrix 1 ![1 / 2, 2] * twoGroup.transitionMatrix⁻¹ =
      fromBlocks !![1, 1 / 2; 1 / 2, 3] !![1, 1 / 2; 1 / 2, 3] 0 0 := by
  have hSN : (fun i => (![1 / 2, 2] : Fin 2 → ℝ) i / twoGroup.population i) = ![1 / 2, 1] := by
    funext i; fin_cases i <;> norm_num [twoGroup]
  refine ⟨?_, ?_⟩
  · rw [twoGroup.infectionRate_eq_diagonal_mul (by intro i; fin_cases i <;> norm_num [twoGroup]),
      hSN]
  · obtain ⟨-, -, h, -⟩ := (age_structured_force_of_infection_and_next_generation_matrix twoGroup
      1 zero_le_one twoGroup_admissible twoGroup_reciprocal).2.2.2.2.2.2.2.2.1 ![1 / 2, 2] (by
        intro i; fin_cases i <;> norm_num)
    rw [h, hSN, twoGroup_K]
    have hM : diagonal ![1 / 2, 1] * !![2, 1; 1 / 2, 3] =
        (!![1, 1 / 2; 1 / 2, 3] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [diagonal_mul]
    rw [hM]

/-- The threshold at `S = (1/2, 2)` is `ρ(diag(S / N) K) < 1`. -/
example : (twoGroup.newInfectionMatrix 1 ![1 / 2, 2] - twoGroup.transitionMatrix).IsHurwitz ↔
    (spectralRadius ℂ ((diagonal (fun i => (![1 / 2, 2] : Fin 2 → ℝ) i / twoGroup.population i) *
      twoGroup.nextGenerationMatrix 1).map (algebraMap ℝ ℂ))).toReal < 1 :=
  twoGroup.isHurwitz_sub_iff_spectralRadius_lt_one zero_le_one twoGroup_admissible (by
    intro i; fin_cases i <;> norm_num)

/-- `R₀` is linear in transmissibility. -/
example : twoGroup.reproductionNumber 3 = 3 * twoGroup.reproductionNumber 1 :=
  twoGroup.reproductionNumber_eq_mul (by norm_num)

/-- Pre-existing immunity scales susceptible rows exactly as reducing susceptibility by `1 - πᵢ`. -/
example (π : Fin 2 → ℝ) :
    diagonal (fun i => (1 - π i) * twoGroup.population i / twoGroup.population i) *
        twoGroup.nextGenerationMatrix 1 =
      Model.nextGenerationMatrix
        ({ twoGroup with susceptibility := fun i => twoGroup.susceptibility i * (1 - π i) }) 1 :=
  twoGroup.nextGenerationMatrix_preexistingImmunity
    (by intro i; fin_cases i <;> norm_num [twoGroup]) 1 π

/-! ### Uniform susceptibility and infectious duration -/

/-- Populations `N = (1, 3)`, contacts `c = [[0, 1], [2, 0]]` (not reciprocal), susceptibility
`σ = 1`, infectious duration `D = 2` and latent rate `ν = 1`. -/
private noncomputable def uniformModel : Model (Fin 2) where
  population := ![1, 3]
  contact := !![0, 1; 2, 0]
  susceptibility := fun _ => 1
  infectiousDuration := fun _ => 2
  latentRate := 1

/-- The similarity `K = diag(N) (q σ D C) diag(N)⁻¹` for a non-symmetric `C`: with `q = 1`,
`K₀₁ = 2 c₀₁ N₀ / N₁ = 2/3` and `K₁₀ = 2 c₁₀ N₁ / N₀ = 12`. -/
example : uniformModel.nextGenerationMatrix 1 =
      diagonal uniformModel.population * ((1 * 1 * 2 : ℝ) • uniformModel.contact) *
        (diagonal uniformModel.population)⁻¹ ∧
    uniformModel.nextGenerationMatrix 1 = !![0, 2 / 3; 12, 0] := by
  refine ⟨uniformModel.nextGenerationMatrix_uniform 1 1 2 (by
    intro i; fin_cases i <;> norm_num [uniformModel]) rfl rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Model.nextGenerationMatrix, uniformModel]

/-- The same data with identity contacts, for which `R₀ = q σ D ρ(1) = 2 q`. -/
private noncomputable def uniformIdentity : Model (Fin 2) where
  population := ![1, 3]
  contact := 1
  susceptibility := fun _ => 1
  infectiousDuration := fun _ => 2
  latentRate := 1

private theorem uniformIdentity_admissible : uniformIdentity.IsAdmissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [uniformIdentity]
  · intro i j
    by_cases h : i = j
    · subst h; simp [uniformIdentity]
    · simp [uniformIdentity, Matrix.one_apply_ne h]
  · intro i; norm_num [uniformIdentity]
  · intro i; norm_num [uniformIdentity]
  · norm_num [uniformIdentity]

private theorem uniformIdentity_R0 {q : ℝ} (hq : 0 ≤ q) :
    uniformIdentity.reproductionNumber q = 2 * q := by
  rw [uniformIdentity.reproductionNumber_uniform (σ := 1) (D := 2) (by norm_num [uniformIdentity])
    (by intro i; fin_cases i <;> norm_num [uniformIdentity]) rfl rfl hq
    zero_le_one two_pos, show uniformIdentity.contact = 1 from rfl,
    Matrix.map_one _ (map_zero _) (map_one _), spectrum.spectralRadius_one]
  norm_num
  ring

/-- The threshold for identity contacts: `F - V` is Hurwitz iff `q < 1/2`. -/
example {q : ℝ} (hq : 0 ≤ q) :
    (uniformIdentity.newInfectionMatrix q uniformIdentity.population -
      uniformIdentity.transitionMatrix).IsHurwitz ↔ q < 1 / 2 := by
  rw [uniformIdentity.isHurwitz_sub_iff_reproductionNumber_lt_one hq uniformIdentity_admissible,
    uniformIdentity_R0 hq]
  constructor <;> intro h <;> linarith

/-! ### An empty age group -/

/-- Populations `N = (1, 0)` and swapped contacts `c = [[0, 1], [1, 0]]`, with `σ = D = ν = 1`:
every hypothesis of `Model.reproductionNumber_uniform` except `Nᵢ ≠ 0` holds. -/
private noncomputable def emptyGroup : Model (Fin 2) where
  population := ![1, 0]
  contact := !![0, 1; 1, 0]
  susceptibility := fun _ => 1
  infectiousDuration := fun _ => 1
  latentRate := 1

/-- Division by the empty group's population is `0`, so `F = 0` and `R₀ = 0`. -/
private theorem emptyGroup_R0 : emptyGroup.reproductionNumber 1 = 0 := by
  have hF : emptyGroup.newInfectionMatrix 1 emptyGroup.population = 0 := by
    have hB : emptyGroup.infectionRate 1 emptyGroup.population = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Model.infectionRate, emptyGroup]
    rw [Model.newInfectionMatrix, hB, fromBlocks_zero]
  simp [Model.reproductionNumber, R0, hF]

/-- `1` is an eigenvalue of the swap matrix, so `ρ(C) ≥ 1`. -/
private theorem one_le_spectralRadius_swap :
    1 ≤ (spectralRadius ℂ (emptyGroup.contact.map (algebraMap ℝ ℂ))).toReal := by
  set M := emptyGroup.contact.map (algebraMap ℝ ℂ)
  have hmem : (1 : ℂ) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two]
    simp [M, emptyGroup]
  have hle : (‖(1 : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ M :=
    le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ M) => (‖k‖₊ : ENNReal)) 1
      (spectrum_subset_quasispectrum ℂ _ hmem)
  have hne : spectralRadius ℂ M ≠ ⊤ := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm M)
  rw [nnNorm_one, ENNReal.coe_one] at hle
  simpa using ENNReal.toReal_mono hne hle

/-- Without `Nᵢ ≠ 0`, the uniform formula fails: here `R₀ = 0 < 1 ≤ q σ D ρ(C)`. -/
example : emptyGroup.reproductionNumber 1 ≠
    1 * 1 * 1 * (spectralRadius ℂ (emptyGroup.contact.map (algebraMap ℝ ℂ))).toReal := by
  rw [emptyGroup_R0]
  have := one_le_spectralRadius_swap
  intro h
  linarith

end DomainsTest.Biology.Epidemiology.AgeStructuredContactMatrix
