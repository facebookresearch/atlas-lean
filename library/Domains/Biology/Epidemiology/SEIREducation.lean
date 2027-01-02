/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# SEIR dynamics with saturation and education

The infectious population has two classes, before and after education. We give the five
compartment equations, identify the disease-free equilibrium and compute the spectral radius
of the next-generation matrix, including the case of no transmission after education.
-/

public section

namespace Domains.Biology.Epidemiology.SEIREducation

open Filter Matrix MathlibExt.Biology.Epidemiology

/-- **Parameters of the SEIR model with education.** Recruitment and natural mortality are
positive. All other rates and both saturation coefficients are nonnegative. Relative
infectiousness after education belongs to $[0,1)$.

Source: [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model with Holling
type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
structure Parameters where
  /-- Recruitment rate. -/
  Λ : ℝ
  /-- Natural mortality rate. -/
  μ : ℝ
  /-- Progression rate from exposure to infectiousness. -/
  κ : ℝ
  /-- Education rate. -/
  σ : ℝ
  /-- Recovery rate before education. -/
  γ₁ : ℝ
  /-- Recovery rate after education. -/
  γ₂ : ℝ
  /-- Disease mortality rate before education. -/
  δ₁ : ℝ
  /-- Disease mortality rate after education. -/
  δ₂ : ℝ
  /-- Transmission coefficient. -/
  β : ℝ
  /-- Saturation coefficient before education. -/
  α₁ : ℝ
  /-- Saturation coefficient after education. -/
  α₂ : ℝ
  /-- Relative infectiousness after education. -/
  η : ℝ
  /-- Positive recruitment. -/
  recruitment_pos : 0 < Λ
  /-- Positive natural mortality. -/
  mortality_pos : 0 < μ
  /-- Nonnegative progression. -/
  progression_nonneg : 0 ≤ κ
  /-- Nonnegative education. -/
  education_nonneg : 0 ≤ σ
  /-- Nonnegative recovery rates. -/
  recovery_nonneg : 0 ≤ γ₁ ∧ 0 ≤ γ₂
  /-- Nonnegative disease mortality rates. -/
  diseaseMortality_nonneg : 0 ≤ δ₁ ∧ 0 ≤ δ₂
  /-- Nonnegative transmission. -/
  transmission_nonneg : 0 ≤ β
  /-- Nonnegative saturation coefficients. -/
  saturation_nonneg : 0 ≤ α₁ ∧ 0 ≤ α₂
  /-- Education reduces infectiousness, possibly to zero. -/
  relative_mem : η ∈ Set.Ico (0 : ℝ) 1

namespace Parameters

noncomputable section

variable (p : Parameters)

/-- **Exit rate from exposure.** The total rate $k_1 = \mu + \kappa$ combines natural death
and progression to infectiousness. -/
def exposedExitRate : ℝ := p.μ + p.κ

/-- **Exit rate from infection before education.** The total rate
$k_2 = \mu + \sigma + \gamma_1 + \delta_1$ includes education, recovery and both causes of death. -/
def uneducatedExitRate : ℝ := p.μ + p.σ + p.γ₁ + p.δ₁

/-- **Exit rate from infection after education.** The total rate
$k_3 = \mu + \gamma_2 + \delta_2$ includes recovery and both causes of death. -/
def educatedExitRate : ℝ := p.μ + p.γ₂ + p.δ₂

/-- **Saturated force of infection with education.** At infectious counts $u$ before education
and $v$ after it, the force is $\beta(u/(1+\alpha_1 u)+\eta v/(1+\alpha_2 v))$. For real inputs
outside the nonnegative quadrant a term with zero denominator is zero.

Source: [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model with Holling
type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
def forceOfInfection (u v : ℝ) : ℝ :=
  p.β * (u / (1 + p.α₁ * u) + p.η * v / (1 + p.α₂ * v))

/-- **Vector field for the SEIR model with education.** Write the state as $(S,E,u,v,R)$ in
order of susceptibility, exposure, infection before and after education, and recovery. With
force of infection $\lambda$ and exit rates $k_1,k_2,k_3$, the derivatives in this order are

$$
(\Lambda-(\mu+\lambda)S,\ \lambda S-k_1 E,\ \kappa E-k_2 u,\ \sigma u-k_3 v,
\ \gamma_1 u+\gamma_2 v-\mu R).
$$

Source: [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model with Holling
type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
def vectorField (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let force := p.forceOfInfection (x 2) (x 3)
  ![p.Λ - (p.μ + force) * x 0, force * x 0 - p.exposedExitRate * x 1,
    p.κ * x 1 - p.uneducatedExitRate * x 2, p.σ * x 2 - p.educatedExitRate * x 3,
    p.γ₁ * x 2 + p.γ₂ * x 3 - p.μ * x 4]

/-- **Feasible region for the SEIR model with education.** All five counts are nonnegative
and sum to at most the recruitment rate divided by natural mortality. -/
def feasibleRegion : Set (Fin 5 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ p.Λ / p.μ}

/-- **Disease-free state of the SEIR model with education.** The susceptible count is
$\Lambda/\mu$ and all four other counts vanish. -/
def diseaseFreeState : Fin 5 → ℝ := ![p.Λ / p.μ, 0, 0, 0, 0]

/-- **Disease-free equilibrium of the SEIR model with education.** The disease-free state
belongs to the feasible region and is an equilibrium. Every equilibrium with no exposed or
infectious individuals is this state.

Source: derived here for [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model
with Holling type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
theorem diseaseFree_equilibrium :
    p.diseaseFreeState ∈ p.feasibleRegion ∧ p.vectorField p.diseaseFreeState = 0 ∧
      ∀ x, p.vectorField x = 0 → x 1 = 0 → x 2 = 0 → x 3 = 0 → x = p.diseaseFreeState := by
  have hμ := p.mortality_pos.ne'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [diseaseFreeState, div_nonneg p.recruitment_pos.le p.mortality_pos.le]
  · simp [diseaseFreeState, Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> simp [vectorField, forceOfInfection, diseaseFreeState, mul_div_cancel₀ _ hμ]
  · intro x hx hE hu hv
    have hs : p.Λ = p.μ * x 0 := by
      simpa [vectorField, forceOfInfection, hu, hv, sub_eq_zero] using congrFun hx 0
    have hr : x 4 = 0 := by
      simpa [vectorField, hu, hv, hμ] using congrFun hx 4
    have hs' : x 0 = p.Λ / p.μ := (eq_div_iff hμ).2 (by rw [mul_comm, ← hs])
    funext i
    fin_cases i <;> simp [diseaseFreeState, hs', hE, hu, hv, hr]

/-- **New infections at the disease-free state with education.** In infected coordinates
$(E,u,v)$ only the first row of the infection matrix can be nonzero. It is
$(0,\beta\Lambda/\mu,\eta\beta\Lambda/\mu)$. -/
def newInfectionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec ![1, 0, 0] ![0, p.β * p.Λ / p.μ, p.η * p.β * p.Λ / p.μ]

/-- **Transfers between infected classes with education.** In coordinates $(E,u,v)$ the
transfer matrix has exit rates $k_1,k_2,k_3$ on the diagonal, $-\kappa,-\sigma$ on the first
subdiagonal and zeros elsewhere. -/
def transferMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.exposedExitRate, 0, 0; -p.κ, p.uneducatedExitRate, 0; 0, -p.σ, p.educatedExitRate]

/-- **Basic reproduction number for the SEIR model with education.** This is the spectral
radius of $FV^{-1}$, with new-infection matrix $F$ and transfer matrix $V$ at the disease-free
state. -/
def reproductionNumber : ℝ := NextGenerationMatrix.R0 p.newInfectionMatrix p.transferMatrix

/-- **Reproduction number formula with education.** For the SEIR model with exit rates
$k_1,k_2,k_3$, the next-generation spectral radius is
$\beta\Lambda\kappa(k_3+\eta\sigma)/(\mu k_1 k_2 k_3)$.

Source: derived here for [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model
with Holling type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
theorem reproductionNumber_eq :
    p.reproductionNumber = p.β * p.Λ * p.κ * (p.educatedExitRate + p.η * p.σ) /
      (p.μ * p.exposedExitRate * p.uneducatedExitRate * p.educatedExitRate) := by
  have hμ := p.mortality_pos
  have h₁ : 0 < p.exposedExitRate := add_pos_of_pos_of_nonneg hμ p.progression_nonneg
  have h₂ : 0 < p.uneducatedExitRate := by
    unfold uneducatedExitRate
    linarith [p.education_nonneg, p.recovery_nonneg.1, p.diseaseMortality_nonneg.1]
  have h₃ : 0 < p.educatedExitRate := by
    unfold educatedExitRate
    linarith [p.recovery_nonneg.2, p.diseaseMortality_nonneg.2]
  have hdet : IsUnit p.transferMatrix.det := by
    simp [transferMatrix, det_fin_three, isUnit_iff_ne_zero, h₁.ne', h₂.ne', h₃.ne']
  -- Solve for the only nonzero row of the next-generation matrix by right multiplication.
  let w : Fin 3 → ℝ :=
    ![p.β * p.Λ * p.κ * (p.educatedExitRate + p.η * p.σ) /
        (p.μ * p.exposedExitRate * p.uneducatedExitRate * p.educatedExitRate),
      p.β * p.Λ * (p.educatedExitRate + p.η * p.σ) /
        (p.μ * p.uneducatedExitRate * p.educatedExitRate),
      p.η * p.β * p.Λ / (p.μ * p.educatedExitRate)]
  have hw : w ᵥ* p.transferMatrix = ![0, p.β * p.Λ / p.μ, p.η * p.β * p.Λ / p.μ] := by
    funext i
    fin_cases i <;> simp [w, transferMatrix, vecMul, dotProduct, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  have hmap : ((vecMulVec ![1, 0, 0] w).map (algebraMap ℝ ℂ)) =
      vecMulVec ![1, 0, 0] (fun i => (w i : ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, vecMulVec_apply]
    fin_cases i <;> simp
  have hw₀ : 0 ≤ w 0 := by
    change 0 ≤ p.β * p.Λ * p.κ * (p.educatedExitRate + p.η * p.σ) /
      (p.μ * p.exposedExitRate * p.uneducatedExitRate * p.educatedExitRate)
    have := p.transmission_nonneg
    have := p.recruitment_pos
    have := p.progression_nonneg
    have := p.relative_mem.1
    have := p.education_nonneg
    positivity
  rw [reproductionNumber, NextGenerationMatrix.R0, newInfectionMatrix, ← hw, vecMulVec_mul,
    vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one, hmap, spectralRadius_vecMulVec,
    ENNReal.coe_toReal, coe_nnNorm]
  change ‖(fun i => (w i : ℂ)) ⬝ᵥ ![1, 0, 0]‖ = w 0
  simp [dotProduct, Fin.sum_univ_succ, Complex.norm_real, abs_of_nonneg hw₀]

/-- **Reproduction number without transmission after education.** If $\eta=0$, the
next-generation spectral radius reduces to $\beta\Lambda\kappa/(\mu k_1 k_2)$.

Source: derived here for [M. A. Safi and S. M. Garba, *Global stability analysis of SEIR model
with Holling type II incidence function* (model (8)) (not read; unverified)][safi2012seir]. -/
theorem reproductionNumber_eq_of_noTransmission (hη : p.η = 0) :
    p.reproductionNumber = p.β * p.Λ * p.κ / (p.μ * p.exposedExitRate * p.uneducatedExitRate) := by
  have h₃ : 0 < p.educatedExitRate := by
    unfold educatedExitRate
    linarith [p.mortality_pos, p.recovery_nonneg.2, p.diseaseMortality_nonneg.2]
  rw [reproductionNumber_eq, hη, zero_mul, add_zero, mul_div_mul_right _ _ h₃.ne']

/-- **Rates supporting an interior endemic state.** The education rate is positive. At least
one infectious class has a positive recovery rate, and at least one has a positive disease
mortality rate. -/
def InteriorRates : Prop :=
  0 < p.σ ∧ 0 < p.γ₁ + p.γ₂ ∧ 0 < p.δ₁ + p.δ₂

/-- **Uniform persistence in the interior for SEIR with education.** There is one positive
radius such that, for every forward solution starting in the interior, the ball of this
radius around the state eventually stays inside the interior. The entry time may depend
on the solution. -/
def UniformlyPersistent : Prop :=
  ∃ ε > 0, ∀ x : ℝ → Fin 5 → ℝ, IsIntegralCurveOn x (fun _ => p.vectorField) (Set.Ici 0) →
    x 0 ∈ interior p.feasibleRegion → ∀ᶠ t in atTop, Metric.ball (x t) ε ⊆ interior p.feasibleRegion

end

end Parameters

end Domains.Biology.Epidemiology.SEIREducation
