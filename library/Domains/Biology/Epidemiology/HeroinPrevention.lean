/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Heroin use, treatment and information-driven prevention

We use the model of ATLAS article `af_9889ef402d019c9597b6d93b`. The scalar next-generation
calculation differentiates the two fluxes of untreated users with the other coordinates held
at the heroin-free equilibrium. Relapse requires contact with treated users, so it does not
contribute at first order there.

## References

* [P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche and D. F. M. Torres,
  *Optimal control of a heroin epidemic mathematical model*
  (§2) (not read; unverified)][sowndarrajan2021heroin].
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.HeroinPrevention

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped NNReal

/-- Nonnegative model parameters: recruitment `Λ`, natural mortality `μ`, initiation `β₁`,
relapse `β₂`, treatment entry `p`, excess mortality `δ₁, δ₂`, departure from education `θ`,
prevention intensity `u₁` and response `ρ`, information production `a`, saturation `b` and
information decay `a₀`. -/
structure Params where
  Λ : ℝ≥0
  μ : ℝ≥0
  β₁ : ℝ≥0
  β₂ : ℝ≥0
  p : ℝ≥0
  δ₁ : ℝ≥0
  δ₂ : ℝ≥0
  θ : ℝ≥0
  u₁ : ℝ≥0
  ρ : ℝ≥0
  a : ℝ≥0
  b : ℝ≥0
  a₀ : ℝ≥0

/-- Coordinates are susceptibles, untreated users, treated users, participants in prevention
education and information density, in that order. -/
abbrev State := Fin 5 → ℝ

noncomputable section

variable (q : Params)

/-- New users per unit time from contact between susceptibles and untreated users. -/
def initiation (S U₁ : ℝ) : ℝ := (q.β₁ : ℝ) * S * U₁

/-- Net outflow from untreated use: mortality and treatment entry, less relapse. -/
def removal (U₁ U₂ : ℝ) : ℝ :=
  ((q.μ : ℝ) + q.δ₁ + q.p) * U₁ - q.β₂ * U₁ * U₂

/-- Autonomous field in `(S, U₁, U₂, E, Z)` order. Education moves susceptibles into `E`
at rate `u₁ ρ S Z`; untreated use drives the saturating information source `a U₁ / (1 + b U₁)`.
Division is total, with value zero at a zero denominator. -/
def field (x : State) : State :=
  let education := (q.u₁ : ℝ) * q.ρ * x 0 * x 4
  ![(q.Λ : ℝ) - initiation q (x 0) (x 1) - q.μ * x 0 + q.θ * x 3 - education,
    initiation q (x 0) (x 1) - removal q (x 1) (x 2),
    (q.p : ℝ) * x 1 - q.β₂ * x 1 * x 2 - ((q.μ : ℝ) + q.δ₂) * x 2,
    education - ((q.μ : ℝ) + q.θ) * x 3,
    (q.a : ℝ) * x 1 / (1 + (q.b : ℝ) * x 1) - q.a₀ * x 4]

/-- Feasible region `D` in the nonnegative orthant. Only the four population coordinates
count towards `Λ / μ`; the information density has its own bound `a Λ / (a₀ μ)`. -/
def region : Set State :=
  {x | 0 ≤ x ∧ x 0 + x 1 + x 2 + x 3 ≤ (q.Λ : ℝ) / q.μ ∧
    x 4 ≤ (q.a : ℝ) * q.Λ / ((q.a₀ : ℝ) * q.μ)}

/-- The heroin-free state `(Λ / μ, 0, 0, 0, 0)`. -/
def free : State := ![(q.Λ : ℝ) / q.μ, 0, 0, 0, 0]

/-- The heroin-free state is stationary for positive natural mortality. -/
theorem field_free (hμ : 0 < q.μ) : field q (free q) = 0 := by
  have hm : (q.μ : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hμ)
  funext i
  fin_cases i <;> simp [field, free, initiation, removal, mul_div_cancel₀ _ hm]

/-- In the derivative of `U₁ + U₂`, treatment and relapse cancel. -/
theorem user_balance (x : State) :
    field q x 1 + field q x 2 = initiation q (x 0) (x 1) -
      ((q.μ : ℝ) + q.δ₁) * x 1 - ((q.μ : ℝ) + q.δ₂) * x 2 := by
  simp [field, removal]
  ring

/-- Spectral radius of the one-compartment next-generation matrix. Its entries `F` and `V`
are the partial derivatives of initiation and net removal with respect to `U₁` at `free q`. -/
def reproductionNumber : ℝ :=
  R0 (deriv (initiation q (free q 0)) 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (deriv (fun u => removal q u (free q 2)) 0 • 1)

/-- For `μ > 0` the next-generation reproduction number is `β₁ Λ / (μ (μ + δ₁ + p))`. -/
theorem reproductionNumber_eq (hμ : 0 < q.μ) :
    reproductionNumber q = (q.β₁ : ℝ) * q.Λ / ((q.μ : ℝ) * (q.μ + q.δ₁ + q.p : ℝ)) := by
  have hm : 0 < (q.μ : ℝ) := by exact_mod_cast hμ
  unfold reproductionNumber initiation removal
  rw [show free q 0 = (q.Λ : ℝ) / q.μ from rfl, show free q 2 = 0 from rfl]
  simp only [mul_zero, sub_zero, deriv_const_mul_id]
  rw [R0_smul_one_of_nonneg (by positivity) (by positivity), ← mul_div_assoc, div_div]

/-- For `μ > 0`, dropping treatment entry from the denominator gives an upper bound on `R₀`.
Thus the strict global threshold implies the local threshold. -/
theorem reproductionNumber_le (hμ : 0 < q.μ) :
    reproductionNumber q ≤ (q.β₁ : ℝ) * q.Λ / ((q.μ : ℝ) * (q.μ + q.δ₁ : ℝ)) := by
  have hm : 0 < (q.μ : ℝ) := by exact_mod_cast hμ
  rw [reproductionNumber_eq q hμ]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right q.p.coe_nonneg) hm.le)

end

end Domains.Biology.Epidemiology.HeroinPrevention
