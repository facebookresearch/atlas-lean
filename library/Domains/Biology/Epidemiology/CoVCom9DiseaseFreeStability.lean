/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

/-!
# Disease-free stability of the CoVCom9 model

For admissible rates and positive initial population, the theorem gives the reproduction number
and the disease-free threshold for feasible trajectories, with no assertion at equality.

## References

* [E. Acheampong et al., *Modelling COVID-19 Transmission Dynamics in Ghana*
  (abstract)][acheampong2021covcom9].
* [E. Acheampong et al., *Mathematical modelling of earlier stages of COVID-19 transmission
  dynamics in Ghana* (equation (20) and Theorem 1)][acheampong2022covcom9].
-/

namespace WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted

open Filter Topology

@[expose] public section

/-- **Parameters of the CoVCom9 model**, with no sign assumptions: recruitment `Λ`, natural death
`μ`, contact rate `φ`, relative infectiousness `α₁, α₂, α₃` of `E, Q, P` and `β₁, β₂, β₃` of
`H, C, F`, transfer rates `ε₁` (E to I), `ε₂` (E to Q), `γ₁` (I to P), `γ₂` (I to R), `υ₁` (Q to P),
`υ₂` (Q to S), `ρ₁, ρ₂, ρ₃` (P to H, C, F), `η` (C to H), `κ₁` (H to R), `κ₂` (H to C), `κ₃` (H to
F), `δ₁` (F to R), `δ₂` (F to H), disease-induced death rates `d₁, …, d₇` of `E, I, Q, P, H, C, F`,
and waning rate `τ` (R to S). -/
structure Params where
  /-- Recruitment rate `Λ` of susceptibles. -/
  Λ : ℝ
  /-- Natural death rate `μ`. -/
  μ : ℝ
  /-- Effective contact rate `φ`. -/
  φ : ℝ
  /-- Relative infectiousness `α₁` of exposed individuals. -/
  α₁ : ℝ
  /-- Relative infectiousness `α₂` of quarantined suspects. -/
  α₂ : ℝ
  /-- Relative infectiousness `α₃` of test-positive individuals. -/
  α₃ : ℝ
  /-- Relative infectiousness `β₁` of hospitalized individuals. -/
  β₁ : ℝ
  /-- Relative infectiousness `β₂` of critical-care individuals. -/
  β₂ : ℝ
  /-- Relative infectiousness `β₃` of self-isolated individuals. -/
  β₃ : ℝ
  /-- Progression rate `ε₁` from exposed to symptomatic infectious. -/
  ε₁ : ℝ
  /-- Quarantine rate `ε₂` of exposed individuals. -/
  ε₂ : ℝ
  /-- Testing rate `γ₁` of symptomatic infectives. -/
  γ₁ : ℝ
  /-- Recovery rate `γ₂` of symptomatic infectives. -/
  γ₂ : ℝ
  /-- Testing rate `υ₁` of quarantined suspects. -/
  υ₁ : ℝ
  /-- Release rate `υ₂` of quarantined suspects back to susceptible. -/
  υ₂ : ℝ
  /-- Hospitalization rate `ρ₁` of test-positive individuals. -/
  ρ₁ : ℝ
  /-- Critical-care admission rate `ρ₂` of test-positive individuals. -/
  ρ₂ : ℝ
  /-- Home-isolation rate `ρ₃` of test-positive individuals. -/
  ρ₃ : ℝ
  /-- Step-down rate `η` from critical care back to hospital. -/
  η : ℝ
  /-- Recovery rate `κ₁` of hospitalized individuals. -/
  κ₁ : ℝ
  /-- Escalation rate `κ₂` from hospital to critical care. -/
  κ₂ : ℝ
  /-- Discharge rate `κ₃` from hospital to home isolation. -/
  κ₃ : ℝ
  /-- Recovery rate `δ₁` of self-isolated individuals. -/
  δ₁ : ℝ
  /-- Readmission rate `δ₂` from home isolation to hospital. -/
  δ₂ : ℝ
  /-- Disease-induced death rate `d₁` of exposed individuals. -/
  d₁ : ℝ
  /-- Disease-induced death rate `d₂` of symptomatic infectives. -/
  d₂ : ℝ
  /-- Disease-induced death rate `d₃` of quarantined suspects. -/
  d₃ : ℝ
  /-- Disease-induced death rate `d₄` of test-positive individuals. -/
  d₄ : ℝ
  /-- Disease-induced death rate `d₅` of hospitalized individuals. -/
  d₅ : ℝ
  /-- Disease-induced death rate `d₆` of critical-care individuals. -/
  d₆ : ℝ
  /-- Disease-induced death rate `d₇` of self-isolated individuals. -/
  d₇ : ℝ
  /-- Waning rate `τ` at which recovered individuals lose immunity. -/
  τ : ℝ

namespace Params

/-- Source parameter restrictions: transfer, death, waning and contact rates
are nonnegative, and all six transmission probabilities lie in `[0, 1]`.
Positive recruitment and natural death are recorded separately to ensure
that the disease-free population `Λ/μ` is positive and well-defined. -/
structure Admissible (P : Params) : Prop where
  recruit_pos : 0 < P.Λ
  death_pos : 0 < P.μ
  contact_nonneg : 0 ≤ P.φ
  wE_nonneg : 0 ≤ P.α₁
  wE_le_one : P.α₁ ≤ 1
  wQ_nonneg : 0 ≤ P.α₂
  wQ_le_one : P.α₂ ≤ 1
  wP_nonneg : 0 ≤ P.α₃
  wP_le_one : P.α₃ ≤ 1
  wH_nonneg : 0 ≤ P.β₁
  wH_le_one : P.β₁ ≤ 1
  wC_nonneg : 0 ≤ P.β₂
  wC_le_one : P.β₂ ≤ 1
  wF_nonneg : 0 ≤ P.β₃
  wF_le_one : P.β₃ ≤ 1
  progI_nonneg : 0 ≤ P.ε₁
  progQ_nonneg : 0 ≤ P.ε₂
  testI_nonneg : 0 ≤ P.γ₁
  recI_nonneg : 0 ≤ P.γ₂
  testQ_nonneg : 0 ≤ P.υ₁
  relQ_nonneg : 0 ≤ P.υ₂
  hosp_nonneg : 0 ≤ P.ρ₁
  crit_nonneg : 0 ≤ P.ρ₂
  home_nonneg : 0 ≤ P.ρ₃
  stepDown_nonneg : 0 ≤ P.η
  recH_nonneg : 0 ≤ P.κ₁
  esc_nonneg : 0 ≤ P.κ₂
  disch_nonneg : 0 ≤ P.κ₃
  recF_nonneg : 0 ≤ P.δ₁
  readm_nonneg : 0 ≤ P.δ₂
  dE_nonneg : 0 ≤ P.d₁
  dI_nonneg : 0 ≤ P.d₂
  dQ_nonneg : 0 ≤ P.d₃
  dP_nonneg : 0 ≤ P.d₄
  dH_nonneg : 0 ≤ P.d₅
  dC_nonneg : 0 ≤ P.d₆
  dF_nonneg : 0 ≤ P.d₇
  waning_nonneg : 0 ≤ P.τ

/-- Total exit rate `π_E = ε₁ + ε₂ + μ + d₁` from the exposed compartment. -/
def piE (P : Params) : ℝ := P.ε₁ + P.ε₂ + P.μ + P.d₁

/-- Total exit rate `π_I = γ₁ + γ₂ + μ + d₂` from the symptomatic compartment. -/
def piI (P : Params) : ℝ := P.γ₁ + P.γ₂ + P.μ + P.d₂

/-- Total exit rate `π_Q = υ₁ + υ₂ + μ + d₃` from the quarantined compartment. -/
def piQ (P : Params) : ℝ := P.υ₁ + P.υ₂ + P.μ + P.d₃

/-- Total exit rate `π_P = ρ₁ + ρ₂ + ρ₃ + μ + d₄` from the test-positive
compartment. -/
def piP (P : Params) : ℝ := P.ρ₁ + P.ρ₂ + P.ρ₃ + P.μ + P.d₄

/-- Total exit rate `π_H = κ₁ + κ₂ + κ₃ + μ + d₅` from the hospital compartment. -/
def piH (P : Params) : ℝ := P.κ₁ + P.κ₂ + P.κ₃ + P.μ + P.d₅

/-- Total exit rate `π_C = η + μ + d₆` from the critical-care compartment. -/
def piC (P : Params) : ℝ := P.η + P.μ + P.d₆

/-- Total exit rate `π_F = δ₁ + δ₂ + μ + d₇` from the home-isolation compartment. -/
def piF (P : Params) : ℝ := P.δ₁ + P.δ₂ + P.μ + P.d₇

/-- Standard incidence
`f = φ (α₁E + I + α₂Q + α₃P + β₁H + β₂C + β₃F) S / N`.
Its epidemiological domain has `N > 0`, as required in the solution clauses. -/
noncomputable def incidence (P : Params) (x : Fin 9 → ℝ) : ℝ :=
  P.φ * (P.α₁ * x 1 + x 2 + P.α₂ * x 3 + P.α₃ * x 4 + P.β₁ * x 5 + P.β₂ * x 6 +
    P.β₃ * x 7) * x 0 / ∑ i, x i

/-- **Vector field of the CoVCom9 model.** For the state
`x = (S, E, I, Q, P, H, C, F, R)` (`x 0 = S`, `x 1 = E`, `x 2 = I`, `x 3 = Q`,
`x 4 = P`, `x 5 = H`, `x 6 = C`, `x 7 = F`, `x 8 = R`), the right-hand side of

`S' = Λ + υ₂Q + τR - f - μS`, `E' = f - π_E E`, `I' = ε₁E - π_I I`,
`Q' = ε₂E - π_Q Q`, `P' = γ₁I + υ₁Q - π_P P`,
`H' = ρ₁P + ηC + δ₂F - π_H H`, `C' = ρ₂P + κ₂H - π_C C`,
`F' = ρ₃P + κ₃H - π_F F`, `R' = γ₂I + κ₁H + δ₁F - τR - μR`,
the source's equations (2.3), with `π_E, …, π_F` as in (3.12). The source prints `υ₂U` in
(2.3a) and `δ₂Q` in (2.3f); the field uses `υ₂Q` and `δ₂F`, the outflows of (2.3d) and (2.3h),
as (3.11) and (3.14) do. -/
noncomputable def field (P : Params) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![P.Λ + P.υ₂ * x 3 + P.τ * x 8 - P.incidence x - P.μ * x 0,
    P.incidence x - P.piE * x 1,
    P.ε₁ * x 1 - P.piI * x 2,
    P.ε₂ * x 1 - P.piQ * x 3,
    P.γ₁ * x 2 + P.υ₁ * x 3 - P.piP * x 4,
    P.ρ₁ * x 4 + P.η * x 6 + P.δ₂ * x 7 - P.piH * x 5,
    P.ρ₂ * x 4 + P.κ₂ * x 5 - P.piC * x 6,
    P.ρ₃ * x 4 + P.κ₃ * x 5 - P.piF * x 7,
    P.γ₂ * x 2 + P.κ₁ * x 5 + P.δ₁ * x 7 - P.τ * x 8 - P.μ * x 8]

/-- The new-infection matrix `F`: the Jacobian of the new infections in
`(E, I, Q, P, H, C, F)` at the disease-free equilibrium. New infections enter
only `E`, so only the first row is nonzero:
`φ (α₁, 1, α₂, α₃, β₁, β₂, β₃)`, since `S / N = 1` there. -/
def newInfectionMatrix (P : Params) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![P.φ * P.α₁, P.φ, P.φ * P.α₂, P.φ * P.α₃, P.φ * P.β₁, P.φ * P.β₂,
    P.φ * P.β₃;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0]

/-- The transfer matrix `V`: the Jacobian of the other transfers in
`(E, I, Q, P, H, C, F)`, with the exit rates on the diagonal and the
off-diagonal transfer rates negated. -/
def transferMatrix (P : Params) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![P.piE, 0, 0, 0, 0, 0, 0;
    (-P.ε₁), P.piI, 0, 0, 0, 0, 0;
    (-P.ε₂), 0, P.piQ, 0, 0, 0, 0;
    0, (-P.γ₁), (-P.υ₁), P.piP, 0, 0, 0;
    0, 0, 0, (-P.ρ₁), P.piH, (-P.η), (-P.δ₂);
    0, 0, 0, (-P.ρ₂), (-P.κ₂), P.piC, 0;
    0, 0, 0, (-P.ρ₃), (-P.κ₃), 0, P.piF]

/-- **Basic reproduction number.** `R₀ = ρ(FV⁻¹)`, the library's
`NextGenerationMatrix.R0` of the new-infection and transfer matrices. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix
    P.transferMatrix

/-- `Θ = ε₁γ₁/(π_E π_I) + ε₂υ₁/(π_E π_Q)`, the factor common to the `α₃`, `β₁`, `β₂` and `β₃`
terms of (3.15). -/
noncomputable def Theta (P : Params) : ℝ :=
  P.ε₁ * P.γ₁ / (P.piE * P.piI) + P.ε₂ * P.υ₁ / (P.piE * P.piQ)

/-- `Δ = π_H π_C π_F - δ₂κ₃π_C - ηκ₂π_F`: the determinant of the coupled
`(H, C, F)` transfer block. -/
def Delta (P : Params) : ℝ :=
  P.piH * P.piC * P.piF - P.δ₂ * P.κ₃ * P.piC - P.η * P.κ₂ * P.piF

/-- **Closed form (3.15) of the basic reproduction number**:
`φ (α₁/π_E + ε₁/(π_E π_I) + α₂ε₂/(π_E π_Q) + Θ/π_P · (α₃ + β₁(ρ₁π_Cπ_F + δ₂ρ₃π_C + ηρ₂π_F)/Δ +
β₂(ρ₂π_Hπ_F + κ₂ρ₁π_F + δ₂(κ₂ρ₃ - κ₃ρ₂))/Δ + β₃(ρ₃π_Hπ_C + κ₃ρ₁π_C + η(κ₃ρ₂ - κ₂ρ₃))/Δ))`. -/
noncomputable def R0Formula (P : Params) : ℝ :=
  P.φ * (P.α₁ / P.piE + P.ε₁ / (P.piE * P.piI) +
    P.α₂ * P.ε₂ / (P.piE * P.piQ) +
    P.Theta / P.piP * (P.α₃ +
      P.β₁ * (P.ρ₁ * P.piC * P.piF + P.δ₂ * P.ρ₃ * P.piC + P.η * P.ρ₂ * P.piF) /
        P.Delta +
      P.β₂ * (P.ρ₂ * P.piH * P.piF + P.κ₂ * P.ρ₁ * P.piF +
        P.δ₂ * (P.κ₂ * P.ρ₃ - P.κ₃ * P.ρ₂)) / P.Delta +
      P.β₃ * (P.ρ₃ * P.piH * P.piC + P.κ₃ * P.ρ₁ * P.piC +
        P.η * (P.κ₃ * P.ρ₂ - P.κ₂ * P.ρ₃)) / P.Delta))

/-- The disease-free equilibrium `(Λ/μ, 0, 0, 0, 0, 0, 0, 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : Fin 9 → ℝ :=
  ![P.Λ / P.μ, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The region `Ω` of the source's (2.5): the nonnegative orthant with total population
`N ≤ Λ/μ`. -/
def Omega (P : Params) : Set (Fin 9 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ P.Λ / P.μ}

/-- The epidemiological subset of `Omega` with positive total population.
The zero boundary remains in `Omega`, but is excluded from all solution domains. -/
def OmegaPositive (P : Params) : Set (Fin 9 → ℝ) :=
  {x | x ∈ P.Omega ∧ 0 < ∑ i, x i}

end Params

end

open Matrix Params Filter Topology

private theorem transfer_mMatrix (P : Params) (hP : P.Admissible) :
    P.transferMatrix.IsNonsingularMMatrix := by
  have hZ : P.transferMatrix.IsZMatrix := by
    intro i j hij
    cases hP
    fin_cases i <;> fin_cases j <;>
      simp_all [transferMatrix, Matrix.of_apply]
  refine ⟨hZ, Matrix.isHurwitz_of_sum_col_neg (fun i j hij => ?_) (fun j => ?_)⟩
  · simpa using hZ i j hij
  · cases hP
    fin_cases j <;>
      simp [transferMatrix, Fin.sum_univ_succ, piE, piI, piQ, piP, piH, piC, piF] <;> linarith

private def infectRow (P : Params) : Fin 7 → ℝ := P.newInfectionMatrix 0

private theorem infectRow_nonneg (P : Params) (hP : P.Admissible) (i : Fin 7) :
    0 ≤ infectRow P i := by
  fin_cases i
  exacts [mul_nonneg hP.contact_nonneg hP.wE_nonneg, hP.contact_nonneg,
    mul_nonneg hP.contact_nonneg hP.wQ_nonneg, mul_nonneg hP.contact_nonneg hP.wP_nonneg,
    mul_nonneg hP.contact_nonneg hP.wH_nonneg, mul_nonneg hP.contact_nonneg hP.wC_nonneg,
    mul_nonneg hP.contact_nonneg hP.wF_nonneg]

set_option maxRecDepth 4096

private noncomputable def lifetimeRow (P : Params) : Fin 7 → ℝ :=
  infectRow P ᵥ* P.transferMatrix⁻¹

private theorem lifetime_nonneg (P : Params) (hP : P.Admissible) (i : Fin 7) :
    0 ≤ lifetimeRow P i := by
  change 0 ≤ ∑ j, infectRow P j * P.transferMatrix⁻¹ j i
  exact Finset.sum_nonneg fun j _ => mul_nonneg (infectRow_nonneg P hP j)
    ((transfer_mMatrix P hP).inv_nonneg j i)

set_option maxHeartbeats 1200000 in
-- Checking the rank-one factorization reduces the literal seven-by-seven matrix.
private theorem r0_eq_lifetime (P : Params) (hP : P.Admissible) : P.R0 = lifetimeRow P 0 := by
  have hF : P.newInfectionMatrix = vecMulVec (Pi.single 0 1) (infectRow P) := by
    ext i j
    by_cases hi : i = 0
    · simp [hi, infectRow, vecMulVec_apply]
    · fin_cases i <;> fin_cases j <;> simp_all [newInfectionMatrix, vecMulVec_apply]
  have hK : (P.newInfectionMatrix * P.transferMatrix⁻¹).map (algebraMap ℝ ℂ) =
      vecMulVec (Pi.single 0 1) (fun j => (lifetimeRow P j : ℂ)) := by
    rw [hF, vecMulVec_mul]
    ext i j
    by_cases hi : i = 0 <;>
      simp [Matrix.map_apply, vecMulVec_apply, lifetimeRow, hi]
  change (spectralRadius ℂ _).toReal = _
  rw [hK, Matrix.spectralRadius_vecMulVec, dotProduct_single_one]
  simp [abs_of_nonneg (lifetime_nonneg P hP 0)]

private theorem delta_pos (P : Params) (hP : P.Admissible) : 0 < P.Delta := by
  have hC : 0 < P.piC := by
    unfold piC
    linarith [hP.stepDown_nonneg, hP.death_pos, hP.dC_nonneg]
  have hF : 0 < P.piF := by
    unfold piF
    linarith [hP.recF_nonneg, hP.readm_nonneg, hP.death_pos, hP.dF_nonneg]
  have he : P.Delta = (P.κ₁ + P.μ + P.d₅) * P.piC * P.piF +
      P.κ₂ * (P.μ + P.d₆) * P.piF + P.κ₃ * P.piC * (P.δ₁ + P.μ + P.d₇) := by
    unfold Delta piH piC piF
    ring
  rw [he]
  cases hP
  positivity

private theorem lifetime_transfer (P : Params) (hP : P.Admissible) :
    lifetimeRow P ᵥ* P.transferMatrix = infectRow P := by
  rw [lifetimeRow, vecMul_vecMul, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (transfer_mMatrix P hP).isUnit), vecMul_one]

-- Solve for the first column without forming the whole inverse.
private theorem lifetime_eq_formula (P : Params) (hP : P.Admissible) :
    lifetimeRow P 0 = P.R0Formula := by
  have hE : P.piE ≠ 0 := by
    unfold piE
    linarith [hP.progI_nonneg, hP.progQ_nonneg, hP.death_pos, hP.dE_nonneg]
  have hI : P.piI ≠ 0 := by
    unfold piI
    linarith [hP.testI_nonneg, hP.recI_nonneg, hP.death_pos, hP.dI_nonneg]
  have hQ : P.piQ ≠ 0 := by
    unfold piQ
    linarith [hP.testQ_nonneg, hP.relQ_nonneg, hP.death_pos, hP.dQ_nonneg]
  have hP' : P.piP ≠ 0 := by
    unfold piP
    linarith [hP.hosp_nonneg, hP.crit_nonneg, hP.home_nonneg, hP.death_pos, hP.dP_nonneg]
  have hD := (delta_pos P hP).ne'
  let d := P.Theta / P.piP
  let a := P.ρ₁ * P.piC * P.piF + P.δ₂ * P.ρ₃ * P.piC + P.η * P.ρ₂ * P.piF
  let b := P.ρ₂ * P.piH * P.piF + P.κ₂ * P.ρ₁ * P.piF + P.δ₂ * (P.κ₂ * P.ρ₃ - P.κ₃ * P.ρ₂)
  let c := P.ρ₃ * P.piH * P.piC + P.κ₃ * P.ρ₁ * P.piC + P.η * (P.κ₃ * P.ρ₂ - P.κ₂ * P.ρ₃)
  let z : Fin 7 → ℝ := ![1 / P.piE, P.ε₁ / (P.piE * P.piI), P.ε₂ / (P.piE * P.piQ),
    d, d * a / P.Delta, d * b / P.Delta, d * c / P.Delta]
  have hz : P.transferMatrix *ᵥ z = Pi.single 0 1 := by
    funext i
    fin_cases i <;>
      simp only [mulVec, dotProduct, transferMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero,
        Fin.sum_univ_succ, cons_val_succ, zero_mul, neg_mul, Finset.univ_unique,
        Fin.default_eq_zero,
        Finset.sum_const_zero, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton,
        one_smul, add_zero, zero_add, ne_eq, one_ne_zero, Fin.reduceEq, not_false_eq_true,
        Pi.single_eq_same, Pi.single_eq_of_ne, z]
    all_goals first
      | solve | field_simp [hE, hI, hQ]
      | solve | field_simp [hE, hI, hQ]; ring
      | solve | dsimp only [d, Theta]; field_simp [hE, hI, hQ, hP']; ring
      | field_simp [hD]; dsimp only [a, b, c, Delta]; ring
  calc
    lifetimeRow P 0 = lifetimeRow P ⬝ᵥ (P.transferMatrix *ᵥ z) := by
      rw [hz, dotProduct_single_one]
    _ = infectRow P ⬝ᵥ z := by rw [dotProduct_mulVec, lifetime_transfer P hP]
    _ = P.R0Formula := by
      simp [dotProduct, Fin.sum_univ_succ, infectRow, newInfectionMatrix, z, R0Formula, d, a, b, c]
      ring

open Matrix Params Filter Topology Set MathlibExt.Analysis.ODE

private noncomputable def pop : (Fin 9 → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

private theorem pop_apply (x : Fin 9 → ℝ) : pop x = ∑ i, x i := by simp [pop]

private def deathWeights (P : Params) : Fin 9 → ℝ :=
  ![0, P.d₁, P.d₂, P.d₃, P.d₄, P.d₅, P.d₆, P.d₇, 0]

private theorem deathWeights_nn (P : Params) (hP : P.Admissible) : 0 ≤ deathWeights P := by
  intro i
  cases hP
  fin_cases i <;> simp_all [deathWeights]

private theorem pop_field (P : Params) (x : Fin 9 → ℝ) :
    pop (P.field x) = P.Λ - P.μ * pop x - deathWeights P ⬝ᵥ x := by
  simp [pop_apply, field, dotProduct, deathWeights, Fin.sum_univ_succ,
    piE, piI, piQ, piP, piH, piC, piF]
  ring

private theorem field_inward (P : Params) (hP : P.Admissible) (x : Fin 9 → ℝ) (hx : 0 ≤ x)
    (i : Fin 9) (hi : x i = 0) : 0 ≤ P.field x i := by
  have x0 : 0 ≤ x 0 := hx 0
  have x1 : 0 ≤ x 1 := hx 1
  have x2 : 0 ≤ x 2 := hx 2
  have x3 : 0 ≤ x 3 := hx 3
  have x4 : 0 ≤ x 4 := hx 4
  have x5 : 0 ≤ x 5 := hx 5
  have x6 : 0 ≤ x 6 := hx 6
  have x7 : 0 ≤ x 7 := hx 7
  have x8 : 0 ≤ x 8 := hx 8
  have hn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun j _ => hx j
  have hinc : 0 ≤ P.incidence x := by
    unfold incidence
    cases hP
    positivity
  cases hP
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at hi <;>
    simp only [field, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, hi,
      mul_zero, sub_zero] <;>
    first | exact hinc | (simp only [incidence, hi, mul_zero, zero_div, sub_zero]; positivity) |
      positivity

private noncomputable def regionForm : Option (Option (Fin 9)) → (Fin 9 → ℝ) →L[ℝ] ℝ
  | none => pop
  | some none => -pop
  | some (some i) => -ContinuousLinearMap.proj i

private def regionBound (l u : ℝ) : Option (Option (Fin 9)) → ℝ
  | none => u
  | some none => -l
  | some (some _) => 0

private noncomputable def region (l u : ℝ) := polyhedron regionForm (regionBound l u)

private theorem mem_region {x : Fin 9 → ℝ} {l u : ℝ} :
    x ∈ region l u ↔ pop x ≤ u ∧ l ≤ pop x ∧ 0 ≤ x := by
  simp [region, polyhedron, Option.forall, regionForm, regionBound, Pi.le_def]

private theorem region_bounded (l u : ℝ) : Bornology.IsBounded (region l u) := by
  refine (Metric.isBounded_Icc (0 : Fin 9 → ℝ) (fun _ => u)).subset fun x hx => ?_
  obtain ⟨hU, _, hnn⟩ := mem_region.mp hx
  refine ⟨hnn, fun j => ?_⟩
  rw [pop_apply] at hU
  exact (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)).trans hU

private theorem region_inward (P : Params) (hP : P.Admissible) {l u : ℝ}
    (hl : (P.μ + ∑ j, deathWeights P j) * l ≤ P.Λ) (hu : P.Λ ≤ P.μ * u)
    (x : Fin 9 → ℝ) (hx : x ∈ region l u) (k) (hk : regionForm k x = regionBound l u k) :
    regionForm k (P.field x) ≤ 0 := by
  obtain ⟨_, _, hnn⟩ := mem_region.mp hx
  have hD := deathWeights_nn P hP
  rcases k with _ | (_ | j)
  · change pop x = u at hk
    change pop _ ≤ 0
    rw [pop_field, hk]
    linarith [dotProduct_nonneg_of_nonneg hD hnn]
  · change -pop x = -l at hk
    have he := neg_inj.mp hk
    change -pop _ ≤ 0
    have hle : deathWeights P ⬝ᵥ x ≤ (∑ j, deathWeights P j) * pop x := by
      rw [Finset.sum_mul]; apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hD j)
      rw [pop_apply]; exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
    rw [pop_field]
    rw [he] at hle ⊢
    linarith [show P.μ * l + (∑ j, deathWeights P j) * l ≤ P.Λ by simpa [add_mul] using hl]
  · change -x j = 0 at hk
    exact neg_nonpos.mpr (field_inward P hP x hnn j (neg_eq_zero.mp hk))

private theorem field_smooth (P : Params) {x : Fin 9 → ℝ} (hx : 0 < pop x) :
    ContDiffAt ℝ 1 P.field x := by
  have hsum : (∑ i, x i) ≠ 0 := by simpa [pop_apply] using hx.ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp only [field, incidence, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> fun_prop (disch := assumption)

-- The lower population face keeps the compact region away from the incidence singularity.
private theorem region_extension (P : Params) {l u : ℝ} (hl : 0 < l) :
    ∃ (K : NNReal) (g : (Fin 9 → ℝ) → Fin 9 → ℝ) (U : Set (Fin 9 → ℝ)),
      LipschitzWith K g ∧ IsOpen U ∧ region l u ⊆ U ∧ EqOn P.field g U := by
  have hc := Metric.isCompact_of_isClosed_isBounded
    (isClosed_polyhedron regionForm (regionBound l u))
    (region_bounded l u)
  obtain ⟨C, hC, hRC, hCP⟩ := exists_compact_between hc
    (isOpen_lt (continuous_const (y := (0 : ℝ))) pop.continuous)
    (fun x hx => hl.trans_le (mem_region.mp hx).2.1)
  have hloc : LocallyLipschitzOn C P.field := by
    intro x hx
    obtain ⟨K, V, hV, hKV⟩ := (field_smooth P (hCP hx)).exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hKV⟩
  obtain ⟨K, hKC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC hloc
  obtain ⟨g, hg, he⟩ := hKC.extend_pi
  exact ⟨K, g, interior C, hg, isOpen_interior, hRC, he.mono interior_subset⟩

private theorem region_curves (P : Params) (hP : P.Admissible) {l u : ℝ} (hl0 : 0 < l)
    (hl : (P.μ + ∑ j, deathWeights P j) * l ≤ P.Λ) (hu : P.Λ ≤ P.μ * u) :
    (∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Ici 0) →
      x 0 ∈ region l u → ∀ t, 0 ≤ t → x t ∈ region l u) ∧
    ∀ x₀ ∈ region l u, ∃ x : ℝ → Fin 9 → ℝ, x 0 = x₀ ∧
      ∀ t, 0 ≤ t → x t ∈ region l u ∧ HasDerivAt x (P.field (x t)) t := by
  obtain ⟨K, g, U, hg, hU, hsub, heq⟩ := region_extension P (u := u) hl0
  have hbd (x) (hx : x ∈ region l u) (k) (hk : regionForm k x = regionBound l u k) :
      regionForm k (g x) ≤ 0 := by
    rw [← heq (hsub hx)]
    exact region_inward P hP hl hu x hx k hk
  constructor
  · intro x hx h0 t ht
    have hc : ContinuousOn x (Ici 0) := fun s hs => (hx s hs).continuousWithinAt
    have hclosed : IsClosed ((x ⁻¹' region l u) ∩ Icc 0 t) := by
      rw [inter_comm]
      exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_polyhedron regionForm (regionBound l u))
    apply hclosed.Icc_subset_of_forall_mem_nhdsWithin h0 _ (right_mem_Icc.mpr ht)
    rintro a ⟨ha, hat⟩
    have cont := (hc a hat.1).mono (Ici_subset_Ici.mpr hat.1)
    obtain ⟨b, hab, hbox⟩ := nhdsGE_basis_Icc.mem_iff.mp (cont (hU.mem_nhds (hsub ha)))
    have hmaps := mapsTo_polyhedron hg.locallyLipschitz hbd (u := x) (a := a) (b := b)
      (fun s hs => by
        rw [← heq (hbox hs)]
        exact (hx s (hat.1.trans hs.1)).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hat.1))) ha
    exact Filter.mem_of_superset (Ioc_mem_nhdsGT hab) (fun s hs => hmaps (Ioc_subset_Icc_self hs))
  · intro x₀ hx₀
    obtain ⟨x, hx₀', hx⟩ := exists_forward_solution_polyhedron hg.locallyLipschitz
      (region_bounded l u) hbd 0 hx₀
    exact ⟨x, hx₀', fun t ht => ⟨(hx t ht).1, heq (hsub (hx t ht).1) ▸ (hx t ht).2⟩⟩

private noncomputable def lowerPop (P : Params) (n : ℝ) :=
  min n (P.Λ / (P.μ + ∑ j, deathWeights P j))

private theorem lower_conditions (P : Params) (hP : P.Admissible) {n : ℝ} (hn : 0 < n) :
    0 < lowerPop P n ∧ lowerPop P n ≤ n ∧
      (P.μ + ∑ j, deathWeights P j) * lowerPop P n ≤ P.Λ := by
  have hd : 0 < P.μ + ∑ j, deathWeights P j := add_pos_of_pos_of_nonneg hP.death_pos
    (Finset.sum_nonneg fun j _ => deathWeights_nn P hP j)
  exact ⟨lt_min hn (div_pos hP.recruit_pos hd), min_le_left _ _,
    (le_div_iff₀' hd).mp (min_le_right _ _)⟩

private theorem forward_bounds (P : Params) (hP : P.Admissible) {x : ℝ → Fin 9 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0)) (hx₀ : 0 ≤ x 0) (hn : 0 < pop (x 0))
    {u : ℝ} (hnu : pop (x 0) ≤ u) (hmu : P.Λ / P.μ ≤ u) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x t ∧ 0 < pop (x t) ∧ pop (x t) ≤ u := by
  obtain ⟨hpos, hle, hbound⟩ := lower_conditions P hP hn
  have H := (region_curves P hP hpos hbound ((div_le_iff₀' hP.death_pos).mp hmu)).1
    x hx (mem_region.mpr ⟨hnu, hle, hx₀⟩) t ht
  obtain ⟨hU, hL, hN⟩ := mem_region.mp H
  exact ⟨hN, hpos.trans_le hL, hU⟩

private theorem feasible_invariant (P : Params) (hP : P.Admissible) {x : ℝ → Fin 9 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0)) (h₀ : x 0 ∈ P.OmegaPositive)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ P.OmegaPositive := by
  obtain ⟨hN, hn, hU⟩ := forward_bounds P hP hx h₀.1.1 (by rw [pop_apply]; exact h₀.2)
    (by rw [pop_apply]; exact h₀.1.2) le_rfl ht
  exact ⟨⟨hN, pop_apply _ ▸ hU⟩, pop_apply _ ▸ hn⟩

private theorem feasible_exists (P : Params) (hP : P.Admissible) {y : Fin 9 → ℝ}
    (hy : y ∈ P.OmegaPositive) : ∃ x : ℝ → Fin 9 → ℝ, x 0 = y ∧
      ∀ t, 0 ≤ t → x t ∈ P.OmegaPositive ∧ HasDerivAt x (P.field (x t)) t := by
  obtain ⟨hl, hle, hbd⟩ := lower_conditions P hP (by rw [pop_apply]; exact hy.2 : 0 < pop y)
  have hu : P.Λ ≤ P.μ * (P.Λ / P.μ) := (div_le_iff₀' hP.death_pos).mp le_rfl
  have hinit := mem_region.mpr ⟨(pop_apply y).trans_le hy.1.2, hle, hy.1.1⟩
  obtain ⟨x, h0, hx⟩ := (region_curves P hP hl hbd hu).2 y hinit
  refine ⟨x, h0, fun t ht => ⟨?_, (hx t ht).2⟩⟩
  obtain ⟨hU, hL, hN⟩ := mem_region.mp (hx t ht).1
  exact ⟨⟨hN, pop_apply _ ▸ hU⟩, pop_apply _ ▸ hl.trans_le hL⟩

private theorem decay_tendsto {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun t => Real.exp (-a * t) * C) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).mul_const C

private theorem population_clauses (P : Params) (hP : P.Admissible) (x : ℝ → Fin 9 → ℝ)
    (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0)) (hx₀ : 0 ≤ x 0) (hn : 0 < ∑ i, x 0 i) :
    (∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ 0 < ∑ i, x t i) ∧
    ∀ ε > 0, ∀ᶠ t in atTop, ∑ i, x t i ≤ P.Λ / P.μ + ε := by
  have h := fun t (ht : 0 ≤ t) => forward_bounds P hP hx hx₀ ((pop_apply _).trans_gt hn)
    (le_max_left _ _) (le_max_right _ _) ht
  refine ⟨fun t ht => ⟨(h t ht).1, pop_apply _ ▸ (h t ht).2.1⟩, ?_⟩
  have hL := div_mul_cancel₀ P.Λ hP.death_pos.ne'
  let L := P.Λ / P.μ
  have hd t (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => pop (x s) - L) (pop (P.field (x t))) (Ici 0) t :=
    (pop.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).sub_const L
  have hbound t (ht : 0 ≤ t) : pop (P.field (x t)) ≤ -P.μ * (pop (x t) - L) := by
    rw [pop_field]
    dsimp [L]
    nlinarith [dotProduct_nonneg_of_nonneg (deathWeights_nn P hP) (h t ht).1]
  intro ε hε
  filter_upwards [(decay_tendsto hP.death_pos (pop (x 0) - L)).eventually (gt_mem_nhds hε),
    eventually_ge_atTop (0 : ℝ)] with t hεt ht
  have hh := le_exp_mul_of_hasDerivWithinAt_Ici hd hbound ht
  change Real.exp (-P.μ * t) * (pop (x 0) - L) < ε at hεt
  rw [← pop_apply]; change pop (x t) ≤ L + ε; linarith

private noncomputable def mass (w : Fin 7 → ℝ) : (Fin 9 → ℝ) →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousLinearMap.proj i.succ.castSucc

private theorem mass_apply (w : Fin 7 → ℝ) (x : Fin 9 → ℝ) :
    mass w x = ∑ i, w i * x i.succ.castSucc := by simp [mass]

private theorem mass_field (P : Params) (w : Fin 7 → ℝ) (x : Fin 9 → ℝ) :
    mass w (P.field x) = w 0 * P.incidence x - mass (w ᵥ* P.transferMatrix) x := by
  simp [mass_apply, field, transferMatrix, Fin.sum_univ_succ, vecHead, vecTail]
  ring

private theorem incidence_eq (P : Params) (x : Fin 9 → ℝ) :
    P.incidence x = mass (infectRow P) x * x 0 / pop x := by
  simp [incidence, pop_apply, mass_apply, Fin.sum_univ_succ, infectRow, newInfectionMatrix]
  ring

private theorem mass_nn {x : Fin 9 → ℝ} {w : Fin 7 → ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    0 ≤ mass w x := (mass_apply ..).trans_ge (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hx _))

private theorem inc_le_force (P : Params) (hP : P.Admissible) {x} (hx : x ∈ P.OmegaPositive) :
    P.incidence x ≤ mass (infectRow P) x := by
  rw [incidence_eq, pop_apply, div_le_iff₀ hx.2]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hx.1.1 j) (Finset.mem_univ _))
    (mass_nn hx.1.1 (infectRow_nonneg P hP))

private theorem dfe_succ (P : Params) (i : Fin 8) : P.diseaseFree i.succ = 0 := by
  fin_cases i <;> rfl

private theorem dist_dfe (P : Params) {x} (hx : x ∈ P.OmegaPositive) :
    dist x P.diseaseFree = P.Λ / P.μ - x 0 := by
  have hs := hx.1.2
  rw [Fin.sum_univ_succ] at hs
  have htail : 0 ≤ ∑ i : Fin 8, x i.succ := Finset.sum_nonneg fun i _ => hx.1.1 _
  have hgap : 0 ≤ P.Λ / P.μ - x 0 := by linarith
  rw [dist_eq_norm]
  have hzero : ‖(x - P.diseaseFree) 0‖ = P.Λ / P.μ - x 0 := by
    change |x 0 - P.Λ / P.μ| = _
    rw [abs_of_nonpos (by linarith)]; ring
  apply le_antisymm _ (hzero ▸ norm_le_pi_norm (x - P.diseaseFree) 0)
  refine (pi_norm_le_iff_of_nonneg hgap).mpr (Fin.cases hzero.le (fun i => ?_))
  rw [Pi.sub_apply, dfe_succ, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hx.1.1 _)]
  have := Finset.single_le_sum (f := fun j : Fin 8 => x j.succ) (fun j _ => hx.1.1 _)
    (Finset.mem_univ i)
  linarith

private theorem mass_le_dist (P : Params) {x : Fin 9 → ℝ} (hx : x ∈ P.OmegaPositive)
    {w : Fin 7 → ℝ} (hw : 0 ≤ w) : mass w x ≤ (∑ j, w j) * dist x P.diseaseFree := by
  rw [mass_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
  have he : P.diseaseFree j.succ.castSucc = 0 := by fin_cases j <;> rfl
  have h := dist_le_pi_dist x P.diseaseFree j.succ.castSucc
  rw [he, Real.dist_eq, sub_zero, abs_of_nonneg (hx.1.1 _)] at h
  exact h

-- On the feasible simplex the susceptible deficit is the distance to equilibrium.
-- The identity `1 + k * w 0 = k` cancels the incidence term in its weighted derivative.
private theorem weighted_estimate (P : Params) (hP : P.Admissible) (w : Fin 7 → ℝ)
    (hw : 0 ≤ w) (hwV : w ᵥ* P.transferMatrix = infectRow P) {k C : ℝ} (hk : 0 < k)
    (hcoef : 1 + k * w 0 = k) (hC : 0 < C) (hCeq : C = 1 + k * ∑ i, w i)
    (x : ℝ → Fin 9 → ℝ) (hx : IsIntegralCurveOn x (fun _ => P.field) (Ici 0))
    (hx₀ : x 0 ∈ P.OmegaPositive) : ∀ t, 0 ≤ t → dist (x t) P.diseaseFree ≤
      Real.exp (-(P.μ / C) * t) * (C * dist (x 0) P.diseaseFree) := by
  let W (t : ℝ) := P.Λ / P.μ - x t 0 + k * mass w (x t)
  let dW (t : ℝ) := -P.field (x t) 0 + k * mass w (P.field (x t))
  have hfeas t (ht : 0 ≤ t) := feasible_invariant P hP hx hx₀ ht
  have hcompare t (ht : 0 ≤ t) : dist (x t) P.diseaseFree ≤ W t ∧
      W t ≤ C * dist (x t) P.diseaseFree := by
    have hn := mass_nn (hfeas t ht).1.1 hw
    have hm := mul_le_mul_of_nonneg_left (mass_le_dist P (hfeas t ht) hw) hk.le
    rw [dist_dfe P (hfeas t ht)] at hm ⊢
    dsimp only [W]
    rw [hCeq]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hk.le hn)
    · linarith only [hm]
  have hd t (ht : 0 ≤ t) : HasDerivWithinAt W (dW t) (Ici 0) t :=
    (((hasDerivWithinAt_pi.mp (hx t ht)) 0).const_sub _).add
      (((mass w).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).const_mul k)
  have hbound t (ht : 0 ≤ t) : dW t ≤ -(P.μ / C) * W t := by
    have hf := hfeas t ht
    have hi := inc_le_force P hP hf
    have hs : 0 ≤ P.υ₂ * x t 3 := mul_nonneg hP.relQ_nonneg (hf.1.1 _)
    have hR : 0 ≤ P.τ * x t 8 := mul_nonneg hP.waning_nonneg (hf.1.1 _)
    have hL := div_mul_cancel₀ P.Λ hP.death_pos.ne'
    have hwle : dW t ≤ -P.μ * dist (x t) P.diseaseFree := by
      rw [dist_dfe P hf]
      dsimp only [dW]
      rw [mass_field, hwV]
      change -(P.Λ + P.υ₂ * x t 3 + P.τ * x t 8 - P.incidence (x t) - P.μ * x t 0) + _ ≤ _
      linarith only [hL, hs, hR, mul_le_mul_of_nonneg_left hi hk.le,
        congrArg (· * P.incidence (x t)) hcoef]
    apply hwle.trans
    have := mul_le_mul_of_nonneg_left (hcompare t ht).2 (div_pos hP.death_pos hC).le
    have hc := div_mul_cancel₀ P.μ hC.ne'
    nlinarith only [this, congrArg (· * dist (x t) P.diseaseFree) hc]
  intro t ht
  exact (hcompare t ht).1.trans ((le_exp_mul_of_hasDerivWithinAt_Ici hd hbound ht).trans
    (mul_le_mul_of_nonneg_left (hcompare 0 le_rfl).2 (Real.exp_pos _).le))

private theorem subthreshold (P : Params) (hP : P.Admissible) (hr : P.R0 < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 9 → ℝ,
      IsIntegralCurveOn x (fun _ => P.field) (Ici 0) → x 0 ∈ P.OmegaPositive →
      dist (x 0) P.diseaseFree < δ → ∀ t, 0 ≤ t → dist (x t) P.diseaseFree < ε) ∧
    ∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Ici 0) →
      x 0 ∈ P.OmegaPositive → Tendsto x atTop (𝓝 P.diseaseFree) := by
  set w := lifetimeRow P with hew
  have hw : 0 ≤ w := lifetime_nonneg P hP
  set k := (1 - P.R0)⁻¹ with hek
  have hk : 0 < k := inv_pos.mpr (sub_pos.mpr hr)
  have hcoef : 1 + k * w 0 = k := by
    rw [hew, ← r0_eq_lifetime P hP]
    have : k * (1 - P.R0) = 1 := inv_mul_cancel₀ (sub_pos.mpr hr).ne'
    linarith only [this]
  set C := 1 + k * ∑ i, w i with heC
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hk.le (Finset.sum_nonneg fun i _ => hw i))
  have est := weighted_estimate P hP w hw (lifetime_transfer P hP) hk hcoef hC heC
  have ha := div_pos hP.death_pos hC
  constructor
  · intro ε hε
    refine ⟨ε / C, div_pos hε hC, ?_⟩
    intro x hx h₀ hδ t ht
    apply (est x hx h₀ t ht).trans_lt
    have hex : Real.exp (-(P.μ / C) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
    exact (mul_le_of_le_one_left (mul_nonneg hC.le dist_nonneg) hex).trans_lt
      ((lt_div_iff₀' hC).mp hδ)
  · intro x hx h₀
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop 0).mono (fun t ht => est x hx h₀ t ht)) (decay_tendsto ha _)

private theorem superthreshold (P : Params) (hP : P.Admissible) (hr : 1 < P.R0) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 9 → ℝ, x₀ ∈ P.OmegaPositive ∧
      ‖x₀ - P.diseaseFree‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 9 → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt x (P.field (x t)) t) ∧
      (∀ t ∈ Icc 0 T, x t ∈ P.OmegaPositive) ∧ ε ≤ ‖x T - P.diseaseFree‖ := by
  set w := lifetimeRow P with hew
  have hw : 0 ≤ w := lifetime_nonneg P hP
  have hv : w ᵥ* P.transferMatrix = infectRow P := lifetime_transfer P hP
  have hrw : 1 < w 0 := by rw [hew, ← r0_eq_lifetime P hP]; exact hr
  set θ := (w 0 - 1) / 2 with hθeq
  have hθ : 0 < θ := half_pos (sub_pos.mpr hrw)
  have hg : 1 < w 0 - θ := by linarith only [hθeq, hrw]
  set L := P.Λ / P.μ with hLeq
  have hL : 0 < L := div_pos hP.recruit_pos hP.death_pos
  set B := 1 + ∑ i, w i with hBeq
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hw i)
  set g := w 0 - θ with hgeq
  have hgpos : 0 < g := zero_lt_one.trans hg
  refine ⟨L - L / g, sub_pos.mpr ((div_lt_iff₀ hgpos).mpr (lt_mul_of_one_lt_right hL hg)), ?_⟩
  intro δ hδ
  set s := min δ L / 2 with hseq
  have hs : 0 < s := half_pos (lt_min hδ hL)
  have hsδ : s < δ := (half_lt_self (lt_min hδ hL)).trans_le (min_le_left _ _)
  have hsL : s < L := (half_lt_self (lt_min hδ hL)).trans_le (min_le_right _ _)
  let y : Fin 9 → ℝ := ![L-s, s, 0, 0, 0, 0, 0, 0, 0]
  have hpop : (∑ i, y i) = L := by simp [y, Fin.sum_univ_succ]
  have hy : y ∈ P.OmegaPositive := by
    refine ⟨⟨?_, hpop.le⟩, hpop ▸ hL⟩
    intro i; fin_cases i <;> simp [y, hs.le, hsL.le]
  have hdist : dist y P.diseaseFree = s := by rw [dist_dfe P hy]; change L - (L - s) = s; ring
  obtain ⟨x, hx0, hx⟩ := feasible_exists P hP hy
  refine ⟨y, hy, by simpa only [← dist_eq_norm, hdist] using hsδ, ?_⟩
  suffices hex : ∃ T, 0 ≤ T ∧ L - L/g ≤ dist (x T) P.diseaseFree by
    obtain ⟨T, hT, hesc⟩ := hex
    exact ⟨T, hT, x, hx0, fun t ht => (hx t ht.1).2, fun t ht => (hx t ht.1).1, hesc⟩
  by_contra! hnear
  -- If the curve never left the neighborhood, this bounded functional would grow exponentially.
  let W (t : ℝ) := mass w (x t) - θ * (L - x t 0)
  let dW (t : ℝ) := mass w (P.field (x t)) + θ * P.field (x t) 0
  have hW0 : 0 < W 0 := by
    dsimp only [W]; rw [hx0, mass_apply]; simp [y, Fin.sum_univ_succ]
    nlinarith only [mul_pos hgpos hs, hgeq, show g * s = (w 0 - θ) * s by rw [hgeq]]
  have hd t (ht : 0 ≤ t) : HasDerivWithinAt (fun t => -W t) (-dW t) (Ici 0) t := by
    have hd' := (hx t ht).2.hasDerivWithinAt (s := Ici 0)
    have H := (((mass w).hasFDerivAt.comp_hasDerivWithinAt t hd').sub
      ((((hasDerivWithinAt_pi.mp hd') 0).const_sub L).const_mul θ)).neg
    simpa [W, dW, Pi.neg_def, Pi.sub_def, Function.comp_def] using H
  have hWB t (ht : 0 ≤ t) : W t ≤ B * dist (x t) P.diseaseFree := by
    have hf := (hx t ht).1
    have hm := mass_le_dist P hf hw
    have hD : 0 ≤ dist (x t) P.diseaseFree := dist_nonneg
    rw [dist_dfe P hf] at hm hD ⊢
    dsimp only [W, hBeq, hLeq] at *
    linarith only [hm, hD, mul_nonneg hθ.le hD]
  let a := θ * P.μ / B
  have ha : 0 < a := div_pos (mul_pos hθ hP.death_pos) hB
  have hbound t (ht : 0 ≤ t) : -dW t ≤ a * (-W t) := by
    have hf := (hx t ht).1
    have hn : 0 < pop (x t) := (pop_apply _).trans_gt hf.2
    have hS := hnear t ht
    rw [dist_dfe P hf] at hS
    change L - x t 0 < L - L/g at hS
    have hNg : pop (x t) ≤ x t 0 * g := ((pop_apply _).trans_le hf.1.2).trans
      ((div_lt_iff₀ hgpos).mp (by linarith only [hS] : L/g < x t 0)).le
    have hi : mass (infectRow P) (x t) ≤ g * P.incidence (x t) := by
      rw [incidence_eq, ← mul_div_assoc, le_div_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_left hNg (mass_nn hf.1.1 (infectRow_nonneg P hP))]
    have hlower : θ * P.μ * dist (x t) P.diseaseFree ≤ dW t := by
      dsimp only [dW]; rw [mass_field, hv, dist_dfe P hf]
      change _ ≤ _ + θ * (P.Λ + P.υ₂ * x t 3 + P.τ * x t 8 - P.incidence (x t) - P.μ * x t 0)
      rw [hgeq] at hi
      have hLμ := div_mul_cancel₀ P.Λ hP.death_pos.ne'
      linarith only [hi, congrArg (θ * ·) hLμ,
        mul_nonneg hθ.le (mul_nonneg hP.relQ_nonneg (hf.1.1 3)),
        mul_nonneg hθ.le (mul_nonneg hP.waning_nonneg (hf.1.1 8))]
    have haB : a * B = θ * P.μ := div_mul_cancel₀ _ hB.ne'
    linarith only [hlower, mul_le_mul_of_nonneg_left (hWB t ht) ha.le,
      congrArg (· * dist (x t) P.diseaseFree) haB]
  have hlarge := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).atTop_mul_const hW0
  obtain ⟨t, ht, hgt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hlarge.eventually_gt_atTop (B * L))).exists
  have he := le_exp_mul_of_hasDerivWithinAt_Ici (a := -a) hd
    (fun s hs => by simpa using hbound s hs) ht
  have hu := hWB t ht
  rw [dist_dfe P (hx t ht).1] at hu
  change W t ≤ B * (L - x t 0) at hu
  change B * L < Real.exp (a * t) * W 0 at hgt
  simp only [neg_neg, mul_neg] at he
  linarith only [he, hu, hgt, mul_nonneg hB.le ((hx t ht).1.1.1 0)]

public section

/-- **Reproduction number and global stability of the CoVCom9 disease-free
state.** For admissible parameters, the next-generation reproduction number
equals (3.15). Forward integral curves with nonnegative initial compartments
and `N(0) > 0` retain nonnegativity and positive population, and satisfy
`∀ ε > 0, eventually N(t) ≤ Λ/μ + ε`. The positive-population feasible region
`OmegaPositive` is invariant for these curves (Lemmas 1–2).
If `R₀ < 1`, the disease-free equilibrium is Lyapunov stable and attracts every
forward integral curve starting in this region. If `R₀ > 1`, arbitrarily close
feasible initial states have finite solution segments that remain feasible
and escape a fixed neighbourhood (Theorem 1).

Source: Acheampong et al. (2021), equations (2.3), (3.13) and (3.15),
Lemmas 1–2 and Theorem 1, https://doi.org/10.48550/arXiv.2102.02984. -/
theorem r0_formula_and_diseaseFree_threshold (P : Params)
    (hP : P.Admissible) :
    P.R0 = P.R0Formula ∧
    (∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) → (0 < ∑ i, x 0 i) →
      ((∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ 0 < ∑ i, x t i) ∧
        ∀ ε > 0, ∀ᶠ t in atTop, ∑ i, x t i ≤ P.Λ / P.μ + ε)) ∧
    (∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
      x 0 ∈ P.OmegaPositive → ∀ t, 0 ≤ t → x t ∈ P.OmegaPositive) ∧
    (P.R0 < 1 →
      (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 9 → ℝ,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) → x 0 ∈ P.OmegaPositive →
          dist (x 0) P.diseaseFree < δ → ∀ t, 0 ≤ t →
            dist (x t) P.diseaseFree < ε) ∧
      ∀ x : ℝ → Fin 9 → ℝ, IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        x 0 ∈ P.OmegaPositive → Tendsto x atTop (𝓝 P.diseaseFree)) ∧
    (1 < P.R0 →
      ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 9 → ℝ, x₀ ∈ P.OmegaPositive ∧
        ‖x₀ - P.diseaseFree‖ < δ ∧
        ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 9 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x (P.field (x t)) t) ∧
          (∀ t ∈ Set.Icc 0 T, x t ∈ P.OmegaPositive) ∧
          ε ≤ ‖x T - P.diseaseFree‖) := by
  refine ⟨(r0_eq_lifetime P hP).trans (lifetime_eq_formula P hP), population_clauses P hP,
    fun _ hx h₀ _ ht => feasible_invariant P hP hx h₀ ht, subthreshold P hP,
    superthreshold P hP⟩

end

end WantedExt.Biology.Epidemiology.CoVCom9DiseaseFreeStabilityWanted
