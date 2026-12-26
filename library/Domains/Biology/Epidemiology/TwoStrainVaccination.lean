/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Domains.Biology.Epidemiology.SIS
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Competitive reproduction numbers of a two-strain SIR model with vaccination

A population of size `N` is split into susceptibles `S`, individuals infectious with strain 1
(`I₁`, blocked by immunity) or with strain 2 (`I₂`, immune-resistant), and partially immune
individuals `R`, who are protected against strain 1 only. With transmission rates `β₁`, `β₂`,
vaccination rate `ν`, recovery rate `γ` and immunity-loss rate `α`, the **integrated immunity
model** of Johnston, Pell, Pemberton and Rubel is

  `S' = -(β₁/N) S I₁ - (β₂/N) S I₂ - ν S + α R`,   `I₁' = (β₁/N) S I₁ - γ I₁`,
  `I₂' = (β₂/N) (S + R) I₂ - γ I₂`,   `R' = γ (I₁ + I₂) - (β₂/N) R I₂ + ν S - α R`

(`field`; the source writes `λ` for the vaccination rate, a reserved word in Lean). Its
reproduction numbers are

  `R₁ = (β₁/γ) · α/(α + ν)`,   `R₂ = β₂/γ`,   `R₀ = max {R₁, R₂}`,
  `R₁₂ = (β₁/β₂) · α/(α + β₂ + ν - γ)`,   `R₂₁ = (β₂/β₁) · (β₁ + α + ν)/(γ + α)`

(`R1`, `R2`, `R0`, `R12`, `R21`), and the source names parameter regimes by these numbers alone
(`Exhibits`, its Definition 1, a naming convention that asserts nothing about the dynamics).

`reproduction_numbers` gives these formulas their next-generation meaning, for `β₁, β₂, γ, α > 0`,
`ν ≥ 0` and `N > 0`. The infected rates split as `I₁' = ℱ₁ - 𝒱₁`, `I₂' = ℱ₂ - 𝒱₂` into new
infections `ℱ = ((β₁/N) S I₁, (β₂/N) (S + R) I₂)` and recoveries `𝒱 = (γ I₁, γ I₂)`. Then:

* the disease-free equilibrium is `(S, I₁, I₂, R) = (N α/(α + ν), 0, 0, N ν/(α + ν))`, the only
  equilibrium with `I₁ = I₂ = 0` and total `N`;
* `R₀ = ρ(F V⁻¹)`, the spectral radius of the next-generation matrix, with `F` and `V` the
  Jacobians of `ℱ` and `𝒱` in `(I₁, I₂)` at the disease-free equilibrium (`F V⁻¹` is diagonal,
  whence the maximum), and `R₁`, `R₂` are the strain-specific numbers there: the `1 × 1`
  next-generation numbers of each strain, which treat the other strain's infectives as uninfected
  (`strainNumber`);
* `R₂ > 1` iff `β₂ > γ`, and then `α + β₂ + ν - γ > 0`; for `β₂ > γ` the strain-2-only equilibrium
  is `(α γ N/(β₂ D), 0, N (β₂ - γ)/β₂, γ N (β₂ + ν - γ)/(β₂ D))` with `D = α + β₂ + ν - γ`, the
  only equilibrium with `I₁ = 0`, `I₂ ≠ 0` and total `N`, and `R₁₂` is the strain-1 number there;
* for `R₁ > 1` the strain-1-only equilibrium is
  `(γ N/β₁, N (α β₁ - (α + ν) γ)/(β₁ (α + γ)), 0, γ N (β₁ - γ + ν)/(β₁ (α + γ)))`, the only
  equilibrium with `I₂ = 0`, `I₁ ≠ 0` and total `N`, and `R₂₁` is the strain-2 number there;
* vaccination lowers `R₁` and `R₁₂` (the latter for `β₂ > γ`) and raises `R₂₁`: as functions of
  the vaccination rate `ν ≥ 0`, the others fixed, `R₁` and `R₁₂` are strictly decreasing and `R₂₁`
  is strictly increasing.

## Main definitions and results

* `field`: the vector field of the model.
* `R1`, `R2`, `R0`, `R12`, `R21`: the reproduction numbers.
* `Behavior`, `Exhibits`: the behaviour classes of the source's Definition 1.
* `reproduction_numbers`: the statement above.

## References

* M. D. Johnston, B. Pell, J. Pemberton and D. A. Rubel, *The effect of vaccination on the
  competitive advantage of two strains of an infectious disease*, Bull. Math. Biol. 87 (2025)
  19; numbering as in arXiv:2312.14997: Section 2 (Definition 1), Sections 2.1, 2.3 and 3.1,
  and Appendix A.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Matrix Set

namespace Domains.Biology.Epidemiology.TwoStrainVaccination

open MathlibExt.Biology.Epidemiology

/-! ### The model and its reproduction numbers -/

/-- **Vector field of the two-strain SIR model with vaccination.** For the state
`x = (S, I₁, I₂, R)` (`x 0 = S`, `x 1 = I₁`, `x 2 = I₂`, `x 3 = R`) of a population of size `N`,
with transmission rates `β₁` (strain 1) and `β₂` (strain 2), vaccination rate `ν`, recovery rate
`γ` and immunity-loss rate `α`, the right-hand side of the integrated immunity model

  `S' = -(β₁/N) S I₁ - (β₂/N) S I₂ - ν S + α R`,   `I₁' = (β₁/N) S I₁ - γ I₁`,
  `I₂' = (β₂/N) (S + R) I₂ - γ I₂`,   `R' = γ (I₁ + I₂) - (β₂/N) R I₂ + ν S - α R`.

The partially immune class `R` is protected against strain 1 only. Lean's convention `a / 0 = 0`
applies when `N = 0`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997 (the source writes `λ` for the vaccination rate `ν`). -/
noncomputable def field (β₁ β₂ ν γ α N : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(β₁ / N * x 0 * x 1) - β₂ / N * x 0 * x 2 - ν * x 0 + α * x 3,
    β₁ / N * x 0 * x 1 - γ * x 1,
    β₂ / N * (x 0 + x 3) * x 2 - γ * x 2,
    γ * (x 1 + x 2) - β₂ / N * x 3 * x 2 + ν * x 0 - α * x 3]

/-- **Strain-1 reproduction number of the two-strain SIR model with vaccination.**
`R₁ = (β₁/γ) · α/(α + ν)`, for transmission rate `β₁`, vaccination rate `ν`, recovery rate `γ`
and immunity-loss rate `α`. Lean's convention `a / 0 = 0` applies when `γ = 0` or `α + ν = 0`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997. -/
noncomputable def R1 (β₁ ν γ α : ℝ) : ℝ :=
  β₁ / γ * (α / (α + ν))

/-- **Strain-2 reproduction number of the two-strain SIR model with vaccination.**
`R₂ = β₂/γ`, for transmission rate `β₂` and recovery rate `γ`. Lean's convention `a / 0 = 0`
applies when `γ = 0`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997. -/
noncomputable def R2 (β₂ γ : ℝ) : ℝ :=
  β₂ / γ

/-- **Basic reproduction number of the two-strain SIR model with vaccination.**
`R₀ = max {R₁, R₂}`, the larger of the strain reproduction numbers `R1 β₁ ν γ α` and `R2 β₂ γ`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997. -/
noncomputable def R0 (β₁ β₂ ν γ α : ℝ) : ℝ :=
  max (R1 β₁ ν γ α) (R2 β₂ γ)

/-- **Strain-1 competitive reproduction number of the two-strain SIR model with vaccination.**
`R₁₂ = (β₁/β₂) · α/(α + β₂ + ν - γ)`, for transmission rates `β₁`, `β₂`, vaccination rate `ν`,
recovery rate `γ` and immunity-loss rate `α`. Lean's convention `a / 0 = 0` applies when
`β₂ = 0` or `α + β₂ + ν - γ = 0`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997. -/
noncomputable def R12 (β₁ β₂ ν γ α : ℝ) : ℝ :=
  β₁ / β₂ * (α / (α + β₂ + ν - γ))

/-- **Strain-2 competitive reproduction number of the two-strain SIR model with vaccination.**
`R₂₁ = (β₂/β₁) · (β₁ + α + ν)/(γ + α)`, for transmission rates `β₁`, `β₂`, vaccination rate
`ν`, recovery rate `γ` and immunity-loss rate `α`. Lean's convention `a / 0 = 0` applies when
`β₁ = 0` or `γ + α = 0`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Section 2.1 of
arXiv:2312.14997. -/
noncomputable def R21 (β₁ β₂ ν γ α : ℝ) : ℝ :=
  β₂ / β₁ * ((β₁ + α + ν) / (γ + α))

/-! ### Behaviour classes -/

-- The four behaviour classes of the source's Definition 1: disease-free, strain 1 only,
-- strain 2 only and co-existence.
inductive Behavior
  | diseaseFree
  | strainOneOnly
  | strainTwoOnly
  | coexistence
  deriving DecidableEq

/-- **Behaviour classes of the two-strain SIR model with vaccination and other two-strain models.**
A two-strain model with basic reproduction number `R₀`, strain reproduction numbers `R₁`, `R₂` and
competitive reproduction numbers `R₁₂`, `R₂₁` is said to exhibit

* disease-free behaviour if `R₀ < 1`;
* strain-1-only behaviour if `R₁ > 1 > R₂`, or `R₁, R₂, R₁₂ > 1 > R₂₁`;
* strain-2-only behaviour if `R₂ > 1 > R₁`, or `R₁, R₂, R₂₁ > 1 > R₁₂`;
* co-existence behaviour if `R₁, R₂, R₁₂, R₂₁ > 1`.

These are names for parameter regimes, defined by the five numbers alone; they assert nothing
about the dynamics. For the two-strain SIR model with vaccination the numbers are `R0`, `R1`,
`R2`, `R12` and `R21`.

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Definition 1 of
arXiv:2312.14997. -/
def Exhibits (R₀ R₁ R₂ R₁₂ R₂₁ : ℝ) : Behavior → Prop
  | .diseaseFree => R₀ < 1
  | .strainOneOnly => (1 < R₁ ∧ R₂ < 1) ∨ (1 < R₁ ∧ 1 < R₂ ∧ 1 < R₁₂ ∧ R₂₁ < 1)
  | .strainTwoOnly => (R₁ < 1 ∧ 1 < R₂) ∨ (1 < R₁ ∧ 1 < R₂ ∧ R₁₂ < 1 ∧ 1 < R₂₁)
  | .coexistence => 1 < R₁ ∧ 1 < R₂ ∧ 1 < R₁₂ ∧ 1 < R₂₁

/-! ### Equilibria and next-generation numbers -/

-- The disease-free equilibrium `(N α/(α + ν), 0, 0, N ν/(α + ν))`.
noncomputable def dfe (ν α N : ℝ) : Fin 4 → ℝ :=
  ![N * α / (α + ν), 0, 0, N * ν / (α + ν)]

-- The strain-1-only equilibrium
-- `(γ N/β₁, N (α β₁ - (α + ν) γ)/(β₁ (α + γ)), 0, γ N (β₁ - γ + ν)/(β₁ (α + γ)))`.
noncomputable def strainOneEq (β₁ ν γ α N : ℝ) : Fin 4 → ℝ :=
  ![γ * N / β₁, N * (α * β₁ - (α + ν) * γ) / (β₁ * (α + γ)), 0,
    γ * N * (β₁ - γ + ν) / (β₁ * (α + γ))]

-- The strain-2-only equilibrium
-- `(α γ N/(β₂ D), 0, N (β₂ - γ)/β₂, γ N (β₂ + ν - γ)/(β₂ D))`, `D = α + β₂ + ν - γ`.
noncomputable def strainTwoEq (β₂ ν γ α N : ℝ) : Fin 4 → ℝ :=
  ![α * γ * N / (β₂ * (α + β₂ + ν - γ)), 0, N * (β₂ - γ) / β₂,
    γ * N * (β₂ + ν - γ) / (β₂ * (α + β₂ + ν - γ))]

-- The new-infection rates `ℱ = ((β₁/N) S I₁, (β₂/N) (S + R) I₂)` of the infected compartments
-- `(I₁, I₂) = (y 0, y 1)`, with `S = x 0` and `R = x 3` read from the state `x`.
noncomputable def newInfections (β₁ β₂ N : ℝ) (x : Fin 4 → ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![β₁ / N * x 0 * y 0, β₂ / N * (x 0 + x 3) * y 1]

-- The other transfers `𝒱 = (γ I₁, γ I₂)` of the infected compartments `(I₁, I₂) = (y 0, y 1)`.
def transfers (γ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![γ * y 0, γ * y 1]

-- The strain-`i` next-generation number at the state `x`: the spectral radius `ρ(F V⁻¹)` of the
-- `1 × 1` matrices `F = ∂ℱᵢ/∂Iᵢ` and `V = ∂𝒱ᵢ/∂Iᵢ` of the strain-`i` subsystem, which treats the
-- other strain's infectives as uninfected (Johnston et al., Appendix A).
noncomputable def strainNumber (β₁ β₂ γ N : ℝ) (x : Fin 4 → ℝ) (i : Fin 2) : ℝ :=
  NextGenerationMatrix.R0 !![deriv (fun t : ℝ => newInfections β₁ β₂ N x (Pi.single i t) i) 0]
    !![deriv (fun t : ℝ => transfers γ (Pi.single i t) i) 0]

/-! ### Proofs -/

section Proofs

variable {β₁ β₂ ν γ α N : ℝ}

theorem field_infected (β₁ β₂ ν γ α N : ℝ) (x : Fin 4 → ℝ) :
    field β₁ β₂ ν γ α N x 1 = newInfections β₁ β₂ N x ![x 1, x 2] 0 - transfers γ ![x 1, x 2] 0 ∧
      field β₁ β₂ ν γ α N x 2 =
        newInfections β₁ β₂ N x ![x 1, x 2] 1 - transfers γ ![x 1, x 2] 1 := by
  simp [field, newInfections, transfers]

-- The disease-free equilibrium is the only equilibrium with `I₁ = I₂ = 0` and total `N`.
theorem eq_dfe_iff (hν : 0 ≤ ν) (hα : 0 < α) (x : Fin 4 → ℝ) :
    (field β₁ β₂ ν γ α N x = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ ∑ i, x i = N) ↔ x = dfe ν α N := by
  have hd : α + ν ≠ 0 := by positivity
  constructor
  · rintro ⟨hf, h1, h2, hs⟩
    have h0 := congrFun hf 0
    simp only [field, h1, h2, Matrix.cons_val_zero, Pi.zero_apply] at h0
    simp only [Fin.sum_univ_four, h1, h2] at hs
    funext i
    fin_cases i
    · change x 0 = N * α / (α + ν)
      field_simp
      linear_combination (-(1 : ℝ)) * h0 + α * hs
    · simpa [dfe] using h1
    · simpa [dfe] using h2
    · change x 3 = N * ν / (α + ν)
      field_simp
      linear_combination h0 + ν * hs
  · rintro rfl
    refine ⟨?_, by simp [dfe], by simp [dfe], ?_⟩
    · funext i
      fin_cases i <;> simp [field, dfe]
      all_goals field_simp
      all_goals ring
    · simp only [Fin.sum_univ_four, dfe]
      simp
      field_simp

theorem dfe_nonneg (hν : 0 ≤ ν) (hα : 0 < α) (hN : 0 < N) (i : Fin 4) : 0 ≤ dfe ν α N i := by
  have : 0 < α + ν := by positivity
  fin_cases i <;>
    simp only [dfe, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    positivity

theorem strainTwoEq_infected_pos (hβ₂ : 0 < β₂) (hγβ : γ < β₂) (hN : 0 < N) :
    0 < strainTwoEq β₂ ν γ α N 2 := by
  have h1 : 0 < β₂ - γ := by linarith
  change 0 < N * (β₂ - γ) / β₂
  positivity

-- The strain-2-only equilibrium is the only equilibrium with `I₁ = 0`, `I₂ ≠ 0` and total `N`
-- (`β₂ > γ`).
theorem eq_strainTwoEq_iff (hβ₂ : 0 < β₂) (hγβ : γ < β₂) (hν : 0 ≤ ν) (hα : 0 < α)
    (hN : 0 < N) (x : Fin 4 → ℝ) :
    (field β₁ β₂ ν γ α N x = 0 ∧ x 1 = 0 ∧ x 2 ≠ 0 ∧ ∑ i, x i = N) ↔
      x = strainTwoEq β₂ ν γ α N := by
  have hD : 0 < α + β₂ + ν - γ := by linarith
  have hN' := hN.ne'
  have hβ₂' := hβ₂.ne'
  have hD' := hD.ne'
  constructor
  · rintro ⟨hf, h1, h2, hs⟩
    have e0 : -(β₂ / N * x 0 * x 2) - ν * x 0 + α * x 3 = 0 := by
      simpa [field, h1] using congrFun hf 0
    have e2 : β₂ / N * (x 0 + x 3) * x 2 - γ * x 2 = 0 := by simpa [field] using congrFun hf 2
    simp only [Fin.sum_univ_four, h1] at hs
    have hc : β₂ / N * (x 0 + x 3) - γ = 0 := by
      have h := mul_right_cancel₀ h2
        (show (β₂ / N * (x 0 + x 3) - γ) * x 2 = 0 * x 2 by linear_combination e2)
      simpa using h
    have hS : x 0 + x 3 = γ * N / β₂ := by
      field_simp at hc ⊢
      linarith
    have hx2 : x 2 = N - γ * N / β₂ := by linarith
    have hx3 : x 3 = γ * N / β₂ - x 0 := by linarith
    rw [hx2, hx3] at e0
    have hx0 : x 0 = α * γ * N / (β₂ * (α + β₂ + ν - γ)) := by
      field_simp at e0 ⊢
      linear_combination (-1 : ℝ) * e0
    funext i
    fin_cases i
    · simpa [strainTwoEq] using hx0
    · simpa [strainTwoEq] using h1
    · change x 2 = N * (β₂ - γ) / β₂
      rw [hx2]
      field_simp
    · change x 3 = γ * N * (β₂ + ν - γ) / (β₂ * (α + β₂ + ν - γ))
      rw [hx3, hx0]
      field_simp
      ring
  · rintro rfl
    refine ⟨?_, by simp [strainTwoEq], ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [field, strainTwoEq]
      all_goals field_simp
      all_goals ring
    · exact (strainTwoEq_infected_pos hβ₂ hγβ hN).ne'
    · simp only [Fin.sum_univ_four, strainTwoEq]
      simp
      field_simp
      ring

theorem strainTwoEq_nonneg (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hγβ : γ < β₂) (hν : 0 ≤ ν)
    (hα : 0 < α) (hN : 0 < N) (i : Fin 4) : 0 ≤ strainTwoEq β₂ ν γ α N i := by
  have hD : 0 < α + β₂ + ν - γ := by linarith
  have h1 : 0 < β₂ - γ := by linarith
  have h2 : 0 < β₂ + ν - γ := by linarith
  fin_cases i <;>
    simp only [strainTwoEq, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    positivity

theorem one_lt_R1_iff (hγ : 0 < γ) (hν : 0 ≤ ν) (hα : 0 < α) :
    1 < R1 β₁ ν γ α ↔ γ * (α + ν) < α * β₁ := by
  have : 0 < α + ν := by positivity
  rw [R1, div_mul_div_comm, one_lt_div (by positivity)]
  constructor <;> intro h <;> linarith

theorem strainOneEq_infected_pos (hβ₁ : 0 < β₁) (hγ : 0 < γ) (hν : 0 ≤ ν) (hα : 0 < α)
    (hN : 0 < N) (hR : 1 < R1 β₁ ν γ α) : 0 < strainOneEq β₁ ν γ α N 1 := by
  have hR' := (one_lt_R1_iff hγ hν hα).1 hR
  have h1 : 0 < α * β₁ - (α + ν) * γ := by linarith
  change 0 < N * (α * β₁ - (α + ν) * γ) / (β₁ * (α + γ))
  positivity

-- The strain-1-only equilibrium is the only equilibrium with `I₂ = 0`, `I₁ ≠ 0` and total `N`
-- (`R₁ > 1`).
theorem eq_strainOneEq_iff (hβ₁ : 0 < β₁) (hγ : 0 < γ) (hν : 0 ≤ ν) (hα : 0 < α)
    (hN : 0 < N) (hR : 1 < R1 β₁ ν γ α) (x : Fin 4 → ℝ) :
    (field β₁ β₂ ν γ α N x = 0 ∧ x 2 = 0 ∧ x 1 ≠ 0 ∧ ∑ i, x i = N) ↔
      x = strainOneEq β₁ ν γ α N := by
  have hN' := hN.ne'
  have hβ₁' := hβ₁.ne'
  have hαγ : 0 < α + γ := by linarith
  have hαγ' := hαγ.ne'
  have hR' := (one_lt_R1_iff hγ hν hα).1 hR
  constructor
  · rintro ⟨hf, h2, h1, hs⟩
    have e0 : -(β₁ / N * x 0 * x 1) - ν * x 0 + α * x 3 = 0 := by
      simpa [field, h2] using congrFun hf 0
    have e1 : β₁ / N * x 0 * x 1 - γ * x 1 = 0 := by simpa [field] using congrFun hf 1
    simp only [Fin.sum_univ_four, h2] at hs
    have hc : β₁ / N * x 0 - γ = 0 := by
      have h := mul_right_cancel₀ h1
        (show (β₁ / N * x 0 - γ) * x 1 = 0 * x 1 by linear_combination e1)
      simpa using h
    have hx0 : x 0 = γ * N / β₁ := by
      field_simp at hc ⊢
      linarith
    have hx3 : x 3 = N - x 0 - x 1 := by linarith
    rw [hx3] at e0
    have hx1 : x 1 = N * (α * β₁ - (α + ν) * γ) / (β₁ * (α + γ)) := by
      rw [hx0] at e0
      field_simp at e0 ⊢
      linear_combination (-1 : ℝ) * e0
    funext i
    fin_cases i
    · simpa [strainOneEq] using hx0
    · simpa [strainOneEq] using hx1
    · simpa [strainOneEq] using h2
    · change x 3 = γ * N * (β₁ - γ + ν) / (β₁ * (α + γ))
      rw [hx3, hx0, hx1]
      field_simp
      ring
  · rintro rfl
    refine ⟨?_, by simp [strainOneEq], ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [field, strainOneEq]
      all_goals field_simp
      all_goals ring
    · exact (strainOneEq_infected_pos hβ₁ hγ hν hα hN hR).ne'
    · simp only [Fin.sum_univ_four, strainOneEq]
      simp
      field_simp
      ring

theorem strainOneEq_nonneg (hβ₁ : 0 < β₁) (hγ : 0 < γ) (hν : 0 ≤ ν) (hα : 0 < α)
    (hN : 0 < N) (hR : 1 < R1 β₁ ν γ α) (i : Fin 4) : 0 ≤ strainOneEq β₁ ν γ α N i := by
  have hR' := (one_lt_R1_iff hγ hν hα).1 hR
  have h1 : 0 < α * β₁ - (α + ν) * γ := by linarith
  have h2 : 0 < β₁ - γ + ν := by nlinarith
  fin_cases i <;>
    simp only [strainOneEq, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    positivity

/-! #### Next-generation numbers -/

/-- The strain-`i` next-generation number at `x` is `c / γ` when the strain-`i` new-infection
rate is linear, `t ↦ c t`, in the strain-`i` infectives, with `c ≥ 0` and `γ > 0`. -/
private theorem strainNumber_of_linear (hγ : 0 < γ) (x : Fin 4 → ℝ) (i : Fin 2) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ t : ℝ, newInfections β₁ β₂ N x (Pi.single i t) i = c * t) :
    strainNumber β₁ β₂ γ N x i = c / γ := by
  have h1 : (fun t : ℝ => newInfections β₁ β₂ N x (Pi.single i t) i) = fun t => c * t :=
    funext h
  have h2 : (fun t : ℝ => transfers γ (Pi.single i t) i) = fun t => γ * t := by
    funext t
    fin_cases i <;> simp [transfers]
  rw [strainNumber, h1, h2]
  simpa using SIS.R0_eq hc hγ

theorem strainNumber_zero (hγ : 0 < γ) (x : Fin 4 → ℝ) (hF : 0 ≤ β₁ / N * x 0) :
    strainNumber β₁ β₂ γ N x 0 = β₁ / N * x 0 / γ :=
  strainNumber_of_linear hγ x 0 (β₁ / N * x 0) hF fun t => by simp [newInfections]

theorem strainNumber_one (hγ : 0 < γ) (x : Fin 4 → ℝ) (hF : 0 ≤ β₂ / N * (x 0 + x 3)) :
    strainNumber β₁ β₂ γ N x 1 = β₂ / N * (x 0 + x 3) / γ :=
  strainNumber_of_linear hγ x 1 (β₂ / N * (x 0 + x 3)) hF fun t => by simp [newInfections]

private theorem R0_diagonal {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    NextGenerationMatrix.R0 (diagonal ![a, b]) (diagonal ![γ, γ]) = max (a / γ) (b / γ) := by
  have hinv : (diagonal ![γ, γ])⁻¹ = diagonal ![γ⁻¹, γ⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hγ.ne']
  have hK : diagonal ![a, b] * (diagonal ![γ, γ])⁻¹ = diagonal ![a / γ, b / γ] := by
    rw [hinv, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [div_eq_mul_inv]
  have hspec : spectrum ℂ ((diagonal ![a / γ, b / γ]).map (algebraMap ℝ ℂ)) =
      {((a / γ : ℝ) : ℂ), ((b / γ : ℝ) : ℂ)} := by
    rw [diagonal_map (map_zero _), spectrum_diagonal]
    ext μ
    simp [Fin.exists_fin_two, eq_comm]
  rw [NextGenerationMatrix.R0, hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec,
    Set.union_singleton, iSup_insert, iSup_insert, iSup_singleton]
  simp only [eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero, max_eq_right zero_le]
  rw [← ENNReal.coe_max, ENNReal.coe_toReal, NNReal.coe_max]
  simp only [coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg ha hγ.le), abs_of_nonneg (div_nonneg hb hγ.le)]

theorem hasFDerivAt_newInfections (β₁ β₂ N : ℝ) (x : Fin 4 → ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (newInfections β₁ β₂ N x) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (diagonal ![β₁ / N * x 0, β₂ / N * (x 0 + x 3)]))) y := by
  have : newInfections β₁ β₂ N x = ⇑(LinearMap.toContinuousLinearMap
      (Matrix.toLin' (diagonal ![β₁ / N * x 0, β₂ / N * (x 0 + x 3)]))) := by
    funext z i
    fin_cases i <;> simp [newInfections, Matrix.mulVec_diagonal]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

theorem hasFDerivAt_transfers (γ : ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (transfers γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (diagonal ![γ, γ]))) y := by
  have : transfers γ = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (diagonal ![γ, γ]))) := by
    funext z i
    fin_cases i <;> simp [transfers, Matrix.mulVec_diagonal]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

theorem R0_fderiv_eq (hγ : 0 < γ) (x : Fin 4 → ℝ) (h₁ : 0 ≤ β₁ / N * x 0)
    (h₂ : 0 ≤ β₂ / N * (x 0 + x 3)) :
    NextGenerationMatrix.R0
        (LinearMap.toMatrix' (fderiv ℝ (newInfections β₁ β₂ N x) 0 :
          (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ))
        (LinearMap.toMatrix' (fderiv ℝ (transfers γ) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) =
      max (β₁ / N * x 0 / γ) (β₂ / N * (x 0 + x 3) / γ) := by
  rw [(hasFDerivAt_newInfections β₁ β₂ N x 0).fderiv, (hasFDerivAt_transfers γ 0).fderiv,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
  exact R0_diagonal h₁ h₂ hγ

/-! #### Monotonicity in the vaccination rate -/

theorem R1_strictAntiOn (hβ₁ : 0 < β₁) (hγ : 0 < γ) (hα : 0 < α) :
    StrictAntiOn (fun ν => R1 β₁ ν γ α) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < α + a := by have := mem_Ici.1 ha; linarith
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hα ha' (by linarith)) (div_pos hβ₁ hγ)

theorem R12_strictAntiOn (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγβ : γ < β₂) (hα : 0 < α) :
    StrictAntiOn (fun ν => R12 β₁ β₂ ν γ α) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 < α + β₂ + a - γ := by have := mem_Ici.1 ha; linarith
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hα ha' (by linarith)) (div_pos hβ₁ hβ₂)

theorem R21_strictMonoOn (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hα : 0 < α) :
    StrictMonoOn (fun ν => R21 β₁ β₂ ν γ α) (Ici 0) := by
  intro a ha b hb hab
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) (by linarith))
    (div_pos hβ₂ hβ₁)

/-! #### The reproduction numbers at the equilibria -/

theorem strainNumber_dfe_zero (hβ₁ : 0 < β₁) (hν : 0 ≤ ν) (hγ : 0 < γ) (hα : 0 < α)
    (hN : 0 < N) : strainNumber β₁ β₂ γ N (dfe ν α N) 0 = R1 β₁ ν γ α := by
  have h0 := dfe_nonneg hν hα hN 0
  rw [strainNumber_zero hγ _ (by positivity)]
  have : 0 < α + ν := by positivity
  simp only [dfe, R1]
  simp
  field_simp

theorem strainNumber_dfe_one (hβ₂ : 0 < β₂) (hν : 0 ≤ ν) (hγ : 0 < γ) (hα : 0 < α)
    (hN : 0 < N) : strainNumber β₁ β₂ γ N (dfe ν α N) 1 = R2 β₂ γ := by
  have h0 := dfe_nonneg hν hα hN 0
  have h3 := dfe_nonneg hν hα hN 3
  rw [strainNumber_one hγ _ (by positivity)]
  have : 0 < α + ν := by positivity
  simp only [dfe, R2]
  simp
  field_simp

theorem R0_dfe (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hν : 0 ≤ ν) (hγ : 0 < γ) (hα : 0 < α)
    (hN : 0 < N) :
    NextGenerationMatrix.R0
        (LinearMap.toMatrix' (fderiv ℝ (newInfections β₁ β₂ N (dfe ν α N)) 0 :
          (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ))
        (LinearMap.toMatrix' (fderiv ℝ (transfers γ) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) =
      R0 β₁ β₂ ν γ α := by
  have h0 := dfe_nonneg hν hα hN 0
  have h3 := dfe_nonneg hν hα hN 3
  rw [R0_fderiv_eq hγ _ (by positivity) (by positivity), R0,
    ← strainNumber_dfe_zero hβ₁ hν hγ hα hN (β₂ := β₂),
    ← strainNumber_dfe_one hβ₂ hν hγ hα hN (β₁ := β₁),
    strainNumber_zero hγ _ (by positivity), strainNumber_one hγ _ (by positivity)]

theorem strainNumber_strainTwoEq (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγβ : γ < β₂) (hν : 0 ≤ ν)
    (hγ : 0 < γ) (hα : 0 < α) (hN : 0 < N) :
    strainNumber β₁ β₂ γ N (strainTwoEq β₂ ν γ α N) 0 = R12 β₁ β₂ ν γ α := by
  have h0 := strainTwoEq_nonneg hβ₂ hγ hγβ hν hα hN 0
  have hD : 0 < α + β₂ + ν - γ := by linarith
  rw [strainNumber_zero hγ _ (by positivity)]
  simp only [strainTwoEq, R12]
  simp
  field_simp

theorem strainNumber_strainOneEq (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hν : 0 ≤ ν) (hγ : 0 < γ)
    (hα : 0 < α) (hN : 0 < N) (hR : 1 < R1 β₁ ν γ α) :
    strainNumber β₁ β₂ γ N (strainOneEq β₁ ν γ α N) 1 = R21 β₁ β₂ ν γ α := by
  have h0 := strainOneEq_nonneg hβ₁ hγ hν hα hN hR 0
  have h3 := strainOneEq_nonneg hβ₁ hγ hν hα hN hR 3
  have hαγ : 0 < α + γ := by linarith
  rw [strainNumber_one hγ _ (by positivity)]
  simp only [strainOneEq, R21]
  simp
  field_simp
  ring

/-! #### Behaviour classes along the vaccination rate -/

-- Increasing the vaccination rate never brings strain-1-only behaviour about: if the model
-- exhibits it at the rate `ν'`, it exhibits it at every rate `ν` with `0 ≤ ν ≤ ν'`.
theorem exhibits_strainOneOnly_of_le (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hα : 0 < α)
    {ν' : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν')
    (h : Exhibits (R0 β₁ β₂ ν' γ α) (R1 β₁ ν' γ α) (R2 β₂ γ) (R12 β₁ β₂ ν' γ α)
      (R21 β₁ β₂ ν' γ α) .strainOneOnly) :
    Exhibits (R0 β₁ β₂ ν γ α) (R1 β₁ ν γ α) (R2 β₂ γ) (R12 β₁ β₂ ν γ α) (R21 β₁ β₂ ν γ α)
      .strainOneOnly := by
  have hν' : 0 ≤ ν' := hν.trans hνν'
  have h1 : R1 β₁ ν' γ α ≤ R1 β₁ ν γ α :=
    (R1_strictAntiOn hβ₁ hγ hα).antitoneOn hν hν' hνν'
  have h21 : R21 β₁ β₂ ν γ α ≤ R21 β₁ β₂ ν' γ α :=
    (R21_strictMonoOn hβ₁ hβ₂ hγ hα).monotoneOn hν hν' hνν'
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hc, hd⟩
  · exact Or.inl ⟨ha.trans_le h1, hb⟩
  · have hγβ : γ < β₂ := (one_lt_div hγ).1 hb
    have h12 : R12 β₁ β₂ ν' γ α ≤ R12 β₁ β₂ ν γ α :=
      (R12_strictAntiOn hβ₁ hβ₂ hγβ hα).antitoneOn hν hν' hνν'
    exact Or.inr ⟨ha.trans_le h1, hb, hc.trans_le h12, h21.trans_lt hd⟩

end Proofs

/-! ### The statement -/

/-- **Reproduction numbers of the two-strain SIR model with vaccination.** Let `β₁, β₂ > 0` be
the transmission rates, `ν ≥ 0` the vaccination rate, `γ > 0` the recovery rate, `α > 0` the
immunity-loss rate and `N > 0` the population size, and let `field` be the vector field of the
model on states `x = (S, I₁, I₂, R)`. The reproduction numbers are `R₁ = (β₁/γ) · α/(α + ν)`,
`R₂ = β₂/γ`, `R₀ = max {R₁, R₂}`, `R₁₂ = (β₁/β₂) · α/(α + β₂ + ν - γ)` and
`R₂₁ = (β₂/β₁) · (β₁ + α + ν)/(γ + α)` (`R1`, `R2`, `R0`, `R12`, `R21`). Write the new infections
as `ℱ = ((β₁/N) S I₁, (β₂/N) (S + R) I₂)` (`newInfections`) and the recoveries as
`𝒱 = (γ I₁, γ I₂)` (`transfers`), and call the strain-`i` number at a state (`strainNumber`) the
spectral radius `ρ(F V⁻¹)` of the `1 × 1` matrices `F = ∂ℱᵢ/∂Iᵢ` and `V = ∂𝒱ᵢ/∂Iᵢ` there, which
treat the other strain's infectives as uninfected. Then:

1. the infected components of `field` are `I₁' = ℱ₁ - 𝒱₁` and `I₂' = ℱ₂ - 𝒱₂`;
2. the disease-free equilibrium `(N α/(α + ν), 0, 0, N ν/(α + ν))` is the only state with
   `field x = 0`, `I₁ = I₂ = 0` and `S + I₁ + I₂ + R = N`, and its coordinates are nonnegative;
3. the spectral radius `ρ(F V⁻¹)` (`NextGenerationMatrix.R0`) of the next-generation matrix, with
   `F` and `V` the Jacobians of `ℱ` and `𝒱` in `(I₁, I₂)` at the disease-free equilibrium, is
   `R₀`;
4. `R₁` and `R₂` are the strain-1 and strain-2 numbers at the disease-free equilibrium;
5. `R₂ > 1` iff `β₂ > γ`, and `β₂ > γ` makes `α + β₂ + ν - γ` positive;
6. if `β₂ > γ`, the strain-2-only equilibrium
   `(α γ N/(β₂ D), 0, N (β₂ - γ)/β₂, γ N (β₂ + ν - γ)/(β₂ D))`, `D = α + β₂ + ν - γ`, is the only
   state with `field x = 0`, `I₁ = 0`, `I₂ ≠ 0` and total `N`; its coordinates are nonnegative,
   its `I₂` is positive, and `R₁₂` is the strain-1 number there;
7. if `R₁ > 1`, the strain-1-only equilibrium
   `(γ N/β₁, N (α β₁ - (α + ν) γ)/(β₁ (α + γ)), 0, γ N (β₁ - γ + ν)/(β₁ (α + γ)))` is the only
   state with `field x = 0`, `I₂ = 0`, `I₁ ≠ 0` and total `N`; its coordinates are nonnegative,
   its `I₁` is positive, and `R₂₁` is the strain-2 number there;
8. vaccination lowers `R₁` and `R₁₂` and raises `R₂₁`: with the other parameters fixed, `R₁` is
   strictly decreasing in the vaccination rate over the rates `≥ 0`, so is `R₁₂` when `β₂ > γ`,
   and `R₂₁` is strictly increasing.

The source names parameter regimes by these numbers (`Exhibits`).

Source: Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, numbering as in
arXiv:2312.14997: the model and the formulas for `R₀`, `R₁`, `R₂`, `R₁₂` and `R₂₁` (Section 2.1);
the disease-free equilibrium (Section 2.3); the split into `ℱ` and `𝒱` and the next-generation
definitions of the five numbers (Appendix A); the strain-2-only and strain-1-only equilibria
(Appendix A.1.2 and A.1.3, for the model with `k` immune stages and resistance level `r`, which
contains this model at `k = r = 1` (Section 3.1); at `k = r = 1` the formula for `I₁` there needs
`ν > 0`). The uniqueness and signs of the three equilibria, item 5 and the monotonicity in item 8:
original to this formalization. -/
theorem reproduction_numbers {β₁ β₂ ν γ α N : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hν : 0 ≤ ν)
    (hγ : 0 < γ) (hα : 0 < α) (hN : 0 < N) :
    (∀ x : Fin 4 → ℝ,
      field β₁ β₂ ν γ α N x 1 = newInfections β₁ β₂ N x ![x 1, x 2] 0 - transfers γ ![x 1, x 2] 0 ∧
      field β₁ β₂ ν γ α N x 2 =
        newInfections β₁ β₂ N x ![x 1, x 2] 1 - transfers γ ![x 1, x 2] 1) ∧
    (∀ x : Fin 4 → ℝ, (field β₁ β₂ ν γ α N x = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ ∑ i, x i = N) ↔
      x = dfe ν α N) ∧
    (∀ i, 0 ≤ dfe ν α N i) ∧
    NextGenerationMatrix.R0
        (LinearMap.toMatrix' (fderiv ℝ (newInfections β₁ β₂ N (dfe ν α N)) 0 :
          (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ))
        (LinearMap.toMatrix' (fderiv ℝ (transfers γ) 0 : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) =
      R0 β₁ β₂ ν γ α ∧
    strainNumber β₁ β₂ γ N (dfe ν α N) 0 = R1 β₁ ν γ α ∧
    strainNumber β₁ β₂ γ N (dfe ν α N) 1 = R2 β₂ γ ∧
    (1 < R2 β₂ γ ↔ γ < β₂) ∧
    (γ < β₂ → 0 < α + β₂ + ν - γ) ∧
    (γ < β₂ →
      (∀ x : Fin 4 → ℝ, (field β₁ β₂ ν γ α N x = 0 ∧ x 1 = 0 ∧ x 2 ≠ 0 ∧ ∑ i, x i = N) ↔
        x = strainTwoEq β₂ ν γ α N) ∧
      (∀ i, 0 ≤ strainTwoEq β₂ ν γ α N i) ∧ 0 < strainTwoEq β₂ ν γ α N 2 ∧
      strainNumber β₁ β₂ γ N (strainTwoEq β₂ ν γ α N) 0 = R12 β₁ β₂ ν γ α) ∧
    (1 < R1 β₁ ν γ α →
      (∀ x : Fin 4 → ℝ, (field β₁ β₂ ν γ α N x = 0 ∧ x 2 = 0 ∧ x 1 ≠ 0 ∧ ∑ i, x i = N) ↔
        x = strainOneEq β₁ ν γ α N) ∧
      (∀ i, 0 ≤ strainOneEq β₁ ν γ α N i) ∧ 0 < strainOneEq β₁ ν γ α N 1 ∧
      strainNumber β₁ β₂ γ N (strainOneEq β₁ ν γ α N) 1 = R21 β₁ β₂ ν γ α) ∧
    StrictAntiOn (fun ν' => R1 β₁ ν' γ α) (Ici 0) ∧
    (γ < β₂ → StrictAntiOn (fun ν' => R12 β₁ β₂ ν' γ α) (Ici 0)) ∧
    StrictMonoOn (fun ν' => R21 β₁ β₂ ν' γ α) (Ici 0) :=
  ⟨field_infected β₁ β₂ ν γ α N, eq_dfe_iff hν hα, dfe_nonneg hν hα hN,
    R0_dfe hβ₁ hβ₂ hν hγ hα hN, strainNumber_dfe_zero hβ₁ hν hγ hα hN,
    strainNumber_dfe_one hβ₂ hν hγ hα hN, one_lt_div hγ, fun h => by linarith,
    fun h => ⟨eq_strainTwoEq_iff hβ₂ h hν hα hN, strainTwoEq_nonneg hβ₂ hγ h hν hα hN,
      strainTwoEq_infected_pos hβ₂ h hN, strainNumber_strainTwoEq hβ₁ hβ₂ h hν hγ hα hN⟩,
    fun h => ⟨eq_strainOneEq_iff hβ₁ hγ hν hα hN h, strainOneEq_nonneg hβ₁ hγ hν hα hN h,
      strainOneEq_infected_pos hβ₁ hγ hν hα hN h,
      strainNumber_strainOneEq hβ₁ hβ₂ hν hγ hα hN h⟩,
    R1_strictAntiOn hβ₁ hγ hα, fun h => R12_strictAntiOn hβ₁ hβ₂ h hα,
    R21_strictMonoOn hβ₁ hβ₂ hγ hα⟩

end Domains.Biology.Epidemiology.TwoStrainVaccination
