/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Home-quarantine COVID-19 model with asymptomatic and diagnosed classes

The population is split into susceptible `S`, home-quarantined `Q`, exposed `E` (infected, not
yet infectious), asymptomatic infectious `A`, symptomatic infectious `I`, diagnosed `D` and
recovered `R` individuals. Susceptible individuals are infected at the rate `β S (I + θ A)`, where
`β` is the contact rate and `θ` the relative infectiousness of asymptomatic cases; they are
quarantined at rate `p` and released at rate `ℓ` (the source writes `λ`, a keyword of Lean).
Exposed individuals leave latency at rate `σ`, a fraction `ρ` of them with symptoms; asymptomatic
and symptomatic cases are diagnosed at rates `ε_A` and `ε_I`, after which they are isolated and do
not transmit; `γ_A`, `γ_I` and `γ_D` are recovery rates and `d_I` and `d_D` disease death rates.
The model of Jia, Ding, Liu, Liao, Li, Duan, Wang and Zhang is

  `S' = -β S (I + θ A) - p S + ℓ Q`,   `Q' = p S - ℓ Q`,   `E' = β S (I + θ A) - σ E`,
  `A' = σ (1 - ρ) E - ε_A A - γ_A A`,   `I' = σ ρ E - γ_I I - d_I I - ε_I I`,
  `D' = ε_A A + ε_I I - d_D D - γ_D D`,   `R' = γ_A A + γ_I I + γ_D D`

(`field`).

With `(E, A, I)` as infected compartments, the infected rates split as `ℱ - 𝒱`
(`field_infected`) into new infections `ℱ = (β S (I + θ A), 0, 0)` and other transfers
`𝒱 = (σ E, -σ (1 - ρ) E + (ε_A + γ_A) A, -σ ρ E + (γ_I + d_I + ε_I) I)`. At the infection-free
state with susceptible level `S₀`, their Jacobians in `(E, A, I)` are

  `F = [[0, β θ S₀, β S₀], [0, 0, 0], [0, 0, 0]]`,
  `V = [[σ, 0, 0], [-σ (1 - ρ), ε_A + γ_A, 0], [-σ ρ, 0, γ_I + d_I + ε_I]]`

(`hasFDerivAt_newInfections`, `hasFDerivAt_transfers`). For `β, θ, S₀ ≥ 0` the matrix `F` is
entrywise nonnegative (`newInfectionMatrix_nonneg`), and for `σ > 0`, `ρ ∈ [0, 1]`,
`ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0` the matrix `V` is a nonsingular M-matrix
(`transferMatrix_isNonsingularMMatrix`). For `σ`, `ε_A + γ_A` and `γ_I + d_I + ε_I` nonzero, the
next-generation matrix `F V⁻¹` vanishes outside its first row,

  `F V⁻¹ = [[R_c(S₀), β θ S₀ / (ε_A + γ_A), β S₀ / (γ_I + d_I + ε_I)], [0, 0, 0], [0, 0, 0]]`,
  `R_c(S) = (β θ (1 - ρ) / (ε_A + γ_A) + β ρ / (γ_I + d_I + ε_I)) S`

(`newInfectionMatrix_mul_inv`, `Rc`), so its spectral radius (`NextGenerationMatrix.R0`) is
`|R_c(S₀)|` (`R0_eq_abs`), and the control reproduction number is `R_c⁰ = R_c(S₀)` when `σ ≠ 0`,
`β, θ, S₀ ≥ 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0` (`R0_eq`). The source
calls `R_c(S(t))`, at the susceptible level `S(t)` of a solution, the effective control
reproduction number `R_c(t)`.

For `β > 0`, `θ > 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0`, the coefficient
`R_c(1)` of `R_c(S) = R_c(1) S` is positive (`Rc_one_pos`), so `R_c` is strictly increasing in the
susceptible level (`Rc_strictMono`). For `β, θ, S ≥ 0` and `ρ ≤ 1`, `R_c(S)` is
nonincreasing in the diagnosis rate `ε_A ≥ 0` when `γ_A > 0` (`Rc_antitoneOn_εA`), and strictly
decreasing when moreover `β, θ, S > 0` and `ρ < 1` (`Rc_strictAntiOn_εA`); for `β, S ≥ 0` and
`ρ ≥ 0`, it is nonincreasing in `ε_I ≥ 0` when `γ_I + d_I > 0` (`Rc_antitoneOn_εI`), and strictly
decreasing when moreover `β, S, ρ > 0` (`Rc_strictAntiOn_εI`).

For `p + ℓ ≠ 0`, the equilibria with no exposed, infectious, diagnosed or recovered individuals and
total population `N` are exactly the quarantine equilibrium
`(ℓ N / (p + ℓ), p N / (p + ℓ), 0, 0, 0, 0, 0)` (`eq_quarantineEquilibrium_iff`). Its susceptible
level `S₀ = ℓ N / (p + ℓ)` gives `R_c(S₀) = ℓ / (p + ℓ) · R_c(N)` (`Rc_quarantineEquilibrium`),
which, for `N > 0` and `R_c(1) > 0`, decreases strictly as the quarantine rate `p ≥ 0` grows when
`ℓ > 0` (`Rc_quarantineEquilibrium_strictAntiOn_p`) and increases strictly with the release rate
`ℓ > 0` when `p > 0` (`Rc_quarantineEquilibrium_strictMonoOn_ℓ`).

## Main definitions

* `Parameters`, `Parameters.IsAdmissible`: the parameters and their standing hypotheses.
* `field`: the vector field of the model.
* `Rc`: the control reproduction number at a susceptible level.

## Main results

* `control_reproduction_number`: for admissible parameters, the next-generation split with its
  Jacobians `F` and `V`, the next-generation matrix `F V⁻¹` and its spectral radius `R_c⁰`, the
  monotonicity of `R_c` in the susceptible level and in the diagnosis rates, and the quarantine
  equilibrium with the dependence of `R_c⁰` on the quarantine and release rates there.

## References

* J. Jia, J. Ding, S. Liu, G. Liao, J. Li, B. Duan, G. Wang and R. Zhang, *Modeling the control of
  COVID-19: impact of policy interventions and meteorological factors*, Electron. J. Differential
  Equations 2020 (2020), No. 23, 1–24, <https://doi.org/10.58997/ejde.2020.23> (preprint
  arXiv:2003.02985), Section 2.1: the model (2.1), the matrices `F` and `V` with the control
  reproduction number (2.2), and the effective control reproduction number (2.3).
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002) 29–48.
-/

@[expose] public section

open Matrix Set

namespace Domains.Biology.Epidemiology.HomeQuarantineCOVID

open MathlibExt.Biology.Epidemiology

/-! ### The model -/

/-- **Parameters of the home-quarantine COVID-19 model**, with no sign assumptions: contact rate
`β`, relative infectiousness `θ` of asymptomatic cases, quarantine rate `p`, release rate `ℓ` of
quarantined individuals (the source's `λ`), rate `σ` of leaving latency, symptomatic fraction `ρ`,
diagnosis rates `εA` and `εI` of asymptomatic and symptomatic cases, recovery rates `γA`, `γI` and
`γD` of asymptomatic, symptomatic and diagnosed cases, and disease death rates `dI` and `dD` of
symptomatic and diagnosed cases.

Source: J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, model (2.1). -/
structure Parameters where
  /-- Contact rate. -/
  β : ℝ
  /-- Infectiousness of asymptomatic cases relative to symptomatic ones. -/
  θ : ℝ
  /-- Quarantine rate of susceptible individuals. -/
  p : ℝ
  /-- Release rate of quarantined individuals. -/
  ℓ : ℝ
  /-- Rate of leaving latency. -/
  σ : ℝ
  /-- Fraction of exposed individuals that become symptomatic. -/
  ρ : ℝ
  /-- Diagnosis rate of asymptomatic cases. -/
  εA : ℝ
  /-- Diagnosis rate of symptomatic cases. -/
  εI : ℝ
  /-- Recovery rate of asymptomatic cases. -/
  γA : ℝ
  /-- Recovery rate of symptomatic cases. -/
  γI : ℝ
  /-- Recovery rate of diagnosed cases. -/
  γD : ℝ
  /-- Disease death rate of symptomatic cases. -/
  dI : ℝ
  /-- Disease death rate of diagnosed cases. -/
  dD : ℝ

/-- **Standing hypotheses of the home-quarantine COVID-19 model**: the contact rate is positive,
`β > 0`, the relative infectiousness of asymptomatic cases satisfies `θ ∈ (0, 1)`, the symptomatic
fraction satisfies `ρ ∈ [0, 1]`, and the rates `p`, `ℓ`, `σ`, `εA`, `εI`, `γA`, `γI`, `γD`, `dI`
and `dD` are positive.

Source: J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, Section 2.1, which
takes every coefficient positive, with `θ ∈ (0, 1)` and `ρ` a proportion; here `ρ ∈ [0, 1]`. -/
structure Parameters.IsAdmissible (P : Parameters) : Prop where
  β_pos : 0 < P.β
  θ_pos : 0 < P.θ
  θ_lt_one : P.θ < 1
  ρ_nonneg : 0 ≤ P.ρ
  ρ_le_one : P.ρ ≤ 1
  p_pos : 0 < P.p
  ℓ_pos : 0 < P.ℓ
  σ_pos : 0 < P.σ
  εA_pos : 0 < P.εA
  εI_pos : 0 < P.εI
  γA_pos : 0 < P.γA
  γI_pos : 0 < P.γI
  γD_pos : 0 < P.γD
  dI_pos : 0 < P.dI
  dD_pos : 0 < P.dD

/-- **Vector field of the home-quarantine COVID-19 model.** For the state
`x = (S, Q, E, A, I, D, R)` (`x 0 = S` susceptible, `x 1 = Q` home-quarantined, `x 2 = E` exposed,
`x 3 = A` asymptomatic infectious, `x 4 = I` symptomatic infectious, `x 5 = D` diagnosed,
`x 6 = R` recovered), the right-hand side of

  `S' = -β S (I + θ A) - p S + ℓ Q`,   `Q' = p S - ℓ Q`,   `E' = β S (I + θ A) - σ E`,
  `A' = σ (1 - ρ) E - ε_A A - γ_A A`,   `I' = σ ρ E - γ_I I - d_I I - ε_I I`,
  `D' = ε_A A + ε_I I - d_D D - γ_D D`,   `R' = γ_A A + γ_I I + γ_D D`.

Diagnosed individuals do not transmit: `D` does not enter the incidence `β S (I + θ A)`.

Source: J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, model (2.1) (the
source writes `λ` for `ℓ`). -/
def field (P : Parameters) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![-(P.β * x 0 * (x 4 + P.θ * x 3)) - P.p * x 0 + P.ℓ * x 1,
    P.p * x 0 - P.ℓ * x 1,
    P.β * x 0 * (x 4 + P.θ * x 3) - P.σ * x 2,
    P.σ * (1 - P.ρ) * x 2 - P.εA * x 3 - P.γA * x 3,
    P.σ * P.ρ * x 2 - P.γI * x 4 - P.dI * x 4 - P.εI * x 4,
    P.εA * x 3 + P.εI * x 4 - P.dD * x 5 - P.γD * x 5,
    P.γA * x 3 + P.γI * x 4 + P.γD * x 5]

/-- **Control reproduction number of the home-quarantine COVID-19 model at a susceptible
level** `S`:

  `R_c(S) = (β θ (1 - ρ) / (ε_A + γ_A) + β ρ / (γ_I + d_I + ε_I)) S`.

In the source's notation, the control reproduction number (2.2) is `R_c⁰ = R_c(S₀)` at the
infection-free susceptible level `S₀`, and the effective control reproduction number (2.3) is
`R_c(t) = R_c(S(t))` at the susceptible level `S(t)` of a solution. Lean's convention `a / 0 = 0`
applies.

Source: J. Jia et al., Electron. J. Differential Equations 2020 (2020), No. 23, (2.2) and (2.3). -/
noncomputable def Rc (P : Parameters) (S : ℝ) : ℝ :=
  (P.β * P.θ * (1 - P.ρ) / (P.εA + P.γA) + P.β * P.ρ / (P.γI + P.dI + P.εI)) * S

-- The quarantine equilibrium `(ℓ N / (p + ℓ), p N / (p + ℓ), 0, 0, 0, 0, 0)` of a population of
-- size `N` without disease, where the quarantine and release flows balance, `p S = ℓ Q`
-- (`eq_quarantineEquilibrium_iff`, for `p + ℓ ≠ 0`).
noncomputable def quarantineEquilibrium (P : Parameters) (N : ℝ) : Fin 7 → ℝ :=
  ![P.ℓ * N / (P.p + P.ℓ), P.p * N / (P.p + P.ℓ), 0, 0, 0, 0, 0]

/-! ### The next-generation split -/

-- The new-infection rates `ℱ = (β S (I + θ A), 0, 0)` of the infected compartments
-- `(E, A, I) = (y 0, y 1, y 2)` at the susceptible level `S`: infection makes exposed individuals.
def newInfections (P : Parameters) (S : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.β * S * (y 2 + P.θ * y 1), 0, 0]

-- The other transfers `𝒱 = (σ E, -σ (1 - ρ) E + (ε_A + γ_A) A, -σ ρ E + (γ_I + d_I + ε_I) I)` out
-- of (and, for `A` and `I`, into) the infected compartments `(E, A, I) = (y 0, y 1, y 2)`.
def transfers (P : Parameters) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.σ * y 0, -(P.σ * (1 - P.ρ) * y 0) + (P.εA + P.γA) * y 1,
    -(P.σ * P.ρ * y 0) + (P.γI + P.dI + P.εI) * y 2]

-- The new-infection matrix `F = [[0, β θ S₀, β S₀], [0, 0, 0], [0, 0, 0]]`: the Jacobian of `ℱ`
-- in `(E, A, I)` at the infection-free state with susceptible level `S₀`
-- (`hasFDerivAt_newInfections`).
def newInfectionMatrix (P : Parameters) (S₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, P.β * P.θ * S₀, P.β * S₀; 0, 0, 0; 0, 0, 0]

-- The transition matrix `V = [[σ, 0, 0], [-σ (1 - ρ), ε_A + γ_A, 0], [-σ ρ, 0, γ_I + d_I + ε_I]]`:
-- the Jacobian of `𝒱` in `(E, A, I)`, which is linear (`hasFDerivAt_transfers`).
def transferMatrix (P : Parameters) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P.σ, 0, 0; -(P.σ * (1 - P.ρ)), P.εA + P.γA, 0; -(P.σ * P.ρ), 0, P.γI + P.dI + P.εI]

/-! ### Proofs -/

section Proofs

variable {P : Parameters}

-- The infected components of the vector field are `E' = ℱ₁ - 𝒱₁`, `A' = ℱ₂ - 𝒱₂` and
-- `I' = ℱ₃ - 𝒱₃`, with `ℱ` at the susceptible level `S = x 0`.
theorem field_infected (P : Parameters) (x : Fin 7 → ℝ) :
    field P x 2 = newInfections P (x 0) ![x 2, x 3, x 4] 0 - transfers P ![x 2, x 3, x 4] 0 ∧
      field P x 3 = newInfections P (x 0) ![x 2, x 3, x 4] 1 - transfers P ![x 2, x 3, x 4] 1 ∧
      field P x 4 = newInfections P (x 0) ![x 2, x 3, x 4] 2 - transfers P ![x 2, x 3, x 4] 2 := by
  refine ⟨by simp [field, newInfections, transfers], ?_, ?_⟩ <;>
  · simp only [field, newInfections, transfers, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

-- `F` is the Jacobian of `ℱ` in `(E, A, I)` at the infection-free state with susceptible level
-- `S₀` (`ℱ` is linear in `(E, A, I)` at a fixed susceptible level).
theorem hasFDerivAt_newInfections (P : Parameters) (S₀ : ℝ) :
    HasFDerivAt (newInfections P S₀)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix P S₀))) 0 := by
  have : newInfections P S₀ =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix P S₀))) := by
    funext y i
    fin_cases i
    · simp only [newInfections, newInfectionMatrix, Fin.isValue, Fin.zero_eta,
        Matrix.cons_val_zero, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Fin.sum_univ_three, zero_mul, Matrix.cons_val_one, zero_add, Matrix.cons_val]
      ring
    all_goals simp [newInfections, newInfectionMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `V` is the Jacobian of `𝒱`, which is linear.
theorem hasFDerivAt_transfers (P : Parameters) :
    HasFDerivAt (transfers P)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix P))) 0 := by
  have : transfers P = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix P))) := by
    funext y i
    fin_cases i <;> simp [transfers, transferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [this]
  exact ContinuousLinearMap.hasFDerivAt _

-- `F` is entrywise nonnegative for `β ≥ 0`, `θ ≥ 0` and `S₀ ≥ 0`.
theorem newInfectionMatrix_nonneg (hβ : 0 ≤ P.β) (hθ : 0 ≤ P.θ) {S₀ : ℝ} (hS₀ : 0 ≤ S₀)
    (i j : Fin 3) : 0 ≤ newInfectionMatrix P S₀ i j := by
  have h₁ : 0 ≤ P.β * P.θ * S₀ := by positivity
  have h₂ : 0 ≤ P.β * S₀ := by positivity
  fin_cases i <;> fin_cases j
  exacts [le_rfl, h₁, h₂, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl]

-- `V` is a nonsingular M-matrix for `σ > 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and
-- `γ_I + d_I + ε_I > 0`: a lower-triangular Z-matrix with positive diagonal.
theorem transferMatrix_isNonsingularMMatrix (hσ : 0 < P.σ) (hρ₀ : 0 ≤ P.ρ) (hρ₁ : P.ρ ≤ 1)
    (ha : 0 < P.εA + P.γA) (hc : 0 < P.γI + P.dI + P.εI) :
    (transferMatrix P).IsNonsingularMMatrix := by
  have h₁ : -(P.σ * (1 - P.ρ)) ≤ 0 := neg_nonpos.2 (mul_nonneg hσ.le (by linarith))
  have h₂ : -(P.σ * P.ρ) ≤ 0 := neg_nonpos.2 (mul_nonneg hσ.le hρ₀)
  refine ⟨fun i j hij => ?_, fun z hz => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, le_rfl, le_rfl, h₁, absurd rfl hij, le_rfl, h₂, le_rfl, absurd rfl hij]
  · -- the eigenvalues of the lower-triangular `-V` are its diagonal entries
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    have key : (z + P.σ) * (z + (P.εA + P.γA)) * (z + (P.γI + P.dI + P.εI)) = 0 := by
      rw [← hz, Matrix.det_fin_three]
      simp only [transferMatrix, Matrix.neg_of, Matrix.neg_cons, neg_zero, Matrix.neg_empty,
        neg_neg, neg_add_rev, Complex.coe_algebraMap, Fin.isValue, Matrix.sub_apply,
        Matrix.algebraMap_matrix_apply, ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Complex.ofReal_neg, sub_neg_eq_add, Matrix.cons_val_one,
        Complex.ofReal_add, Matrix.cons_val, Fin.reduceEq, Complex.ofReal_zero, sub_self,
        mul_zero, sub_zero, zero_ne_one, one_ne_zero, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, zero_sub, mul_neg, zero_mul, add_zero]
      ring
    have hre : ∀ r : ℝ, 0 < r → z + r = 0 → z.re < 0 := fun r hr h => by
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h'
      linarith
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hre _ hσ h
      · exact hre _ ha (by exact_mod_cast h)
    · exact hre _ hc (by exact_mod_cast h)

private theorem transferMatrix_inv (hσ : P.σ ≠ 0) (ha : P.εA + P.γA ≠ 0)
    (hc : P.γI + P.dI + P.εI ≠ 0) :
    (transferMatrix P)⁻¹ = !![P.σ⁻¹, 0, 0; (1 - P.ρ) / (P.εA + P.γA), (P.εA + P.γA)⁻¹, 0;
      P.ρ / (P.γI + P.dI + P.εI), 0, (P.γI + P.dI + P.εI)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transferMatrix, Matrix.mul_fin_three, Matrix.one_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

-- The next-generation matrix vanishes outside its first row
-- `(R_c(S₀), β θ S₀ / (ε_A + γ_A), β S₀ / (γ_I + d_I + ε_I))`, for `σ`, `ε_A + γ_A` and
-- `γ_I + d_I + ε_I` nonzero.
theorem newInfectionMatrix_mul_inv (hσ : P.σ ≠ 0) (ha : P.εA + P.γA ≠ 0)
    (hc : P.γI + P.dI + P.εI ≠ 0) (S₀ : ℝ) :
    newInfectionMatrix P S₀ * (transferMatrix P)⁻¹ =
      !![Rc P S₀, P.β * P.θ * S₀ / (P.εA + P.γA), P.β * S₀ / (P.γI + P.dI + P.εI);
        0, 0, 0; 0, 0, 0] := by
  rw [transferMatrix_inv hσ ha hc, newInfectionMatrix, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rc] <;> field_simp

-- The spectral radius of `F V⁻¹`, whose eigenvalues are `R_c(S₀)` and `0`, is `|R_c(S₀)|`, for
-- `σ`, `ε_A + γ_A` and `γ_I + d_I + ε_I` nonzero.
theorem R0_eq_abs (hσ : P.σ ≠ 0) (ha : P.εA + P.γA ≠ 0) (hc : P.γI + P.dI + P.εI ≠ 0)
    (S₀ : ℝ) :
    NextGenerationMatrix.R0 (newInfectionMatrix P S₀) (transferMatrix P) = |Rc P S₀| := by
  set r := Rc P S₀
  set u := P.β * P.θ * S₀ / (P.εA + P.γA)
  set v := P.β * S₀ / (P.γI + P.dI + P.εI)
  have hs : spectrum ℂ ((!![r, u, v; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map
      (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply, mul_eq_zero, sub_eq_zero]
  rw [NextGenerationMatrix.R0, newInfectionMatrix_mul_inv hσ ha hc, spectralRadius,
    quasispectrum_eq_spectrum_union_zero, hs, Set.union_singleton, Set.insert_eq_of_mem (by simp),
    iSup_insert, iSup_singleton]
  simp

-- `R_c(S₀) ≥ 0` for `β, θ, S₀ ≥ 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0`.
theorem Rc_nonneg (hβ : 0 ≤ P.β) (hθ : 0 ≤ P.θ) (hρ₀ : 0 ≤ P.ρ) (hρ₁ : P.ρ ≤ 1)
    (ha : 0 < P.εA + P.γA) (hc : 0 < P.γI + P.dI + P.εI) {S₀ : ℝ} (hS₀ : 0 ≤ S₀) :
    0 ≤ Rc P S₀ := by
  have h1 : 0 ≤ 1 - P.ρ := by linarith
  unfold Rc
  positivity

-- The control reproduction number `R_c⁰`, the spectral radius of `F V⁻¹`, is `R_c(S₀)` for
-- `σ ≠ 0`, `β, θ, S₀ ≥ 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0`.
theorem R0_eq (hσ : P.σ ≠ 0) (hβ : 0 ≤ P.β) (hθ : 0 ≤ P.θ) (hρ₀ : 0 ≤ P.ρ) (hρ₁ : P.ρ ≤ 1)
    (ha : 0 < P.εA + P.γA) (hc : 0 < P.γI + P.dI + P.εI) {S₀ : ℝ} (hS₀ : 0 ≤ S₀) :
    NextGenerationMatrix.R0 (newInfectionMatrix P S₀) (transferMatrix P) = Rc P S₀ := by
  rw [R0_eq_abs hσ ha.ne' hc.ne', abs_of_nonneg (Rc_nonneg hβ hθ hρ₀ hρ₁ ha hc hS₀)]

/-! #### Monotonicity of `R_c` -/

-- `R_c(S) = R_c(1) S`: the control reproduction number is proportional to the susceptible level.
private theorem Rc_eq_mul (P : Parameters) (S : ℝ) : Rc P S = Rc P 1 * S := by
  simp only [Rc, mul_one]

-- `R_c(1) > 0` for `β > 0`, `θ > 0`, `ρ ∈ [0, 1]`, `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0`.
theorem Rc_one_pos (hβ : 0 < P.β) (hθ : 0 < P.θ) (hρ₀ : 0 ≤ P.ρ) (hρ₁ : P.ρ ≤ 1)
    (ha : 0 < P.εA + P.γA) (hc : 0 < P.γI + P.dI + P.εI) : 0 < Rc P 1 := by
  simp only [Rc, mul_one]
  rcases hρ₁.lt_or_eq with h | h
  · have h1 : 0 < 1 - P.ρ := by linarith
    have : 0 < P.β * P.θ * (1 - P.ρ) / (P.εA + P.γA) := by positivity
    have : 0 ≤ P.β * P.ρ / (P.γI + P.dI + P.εI) := by positivity
    linarith
  · rw [h]
    have : 0 < P.β * 1 / (P.γI + P.dI + P.εI) := by positivity
    simpa using this

-- `R_c` is strictly increasing in the susceptible level, for `β > 0`, `θ > 0`, `ρ ∈ [0, 1]`,
-- `ε_A + γ_A > 0` and `γ_I + d_I + ε_I > 0`.
theorem Rc_strictMono (hβ : 0 < P.β) (hθ : 0 < P.θ) (hρ₀ : 0 ≤ P.ρ) (hρ₁ : P.ρ ≤ 1)
    (ha : 0 < P.εA + P.γA) (hc : 0 < P.γI + P.dI + P.εI) : StrictMono (Rc P) := by
  intro S T h
  rw [Rc_eq_mul P S, Rc_eq_mul P T]
  exact mul_lt_mul_of_pos_left h (Rc_one_pos hβ hθ hρ₀ hρ₁ ha hc)

-- `R_c(S)` is nonincreasing in the diagnosis rate `ε_A ≥ 0` of asymptomatic cases, for
-- `β, θ, S ≥ 0`, `ρ ≤ 1` and `γ_A > 0`.
theorem Rc_antitoneOn_εA (hβ : 0 ≤ P.β) (hθ : 0 ≤ P.θ) (hρ₁ : P.ρ ≤ 1) (hγA : 0 < P.γA)
    {S : ℝ} (hS : 0 ≤ S) : AntitoneOn (fun e => Rc { P with εA := e } S) (Ici 0) := by
  intro e₁ he₁ e₂ he₂ h
  have he₁ : (0 : ℝ) ≤ e₁ := he₁
  have h1 : 0 ≤ P.β * P.θ * (1 - P.ρ) := mul_nonneg (mul_nonneg hβ hθ) (by linarith)
  simp only [Rc]
  refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) hS
  exact div_le_div_of_nonneg_left h1 (by linarith) (by linarith)

-- `R_c(S)` is strictly decreasing in `ε_A ≥ 0`, for `β, θ, S > 0`, `ρ < 1` and `γ_A > 0`.
theorem Rc_strictAntiOn_εA (hβ : 0 < P.β) (hθ : 0 < P.θ) (hρ : P.ρ < 1) (hγA : 0 < P.γA)
    {S : ℝ} (hS : 0 < S) : StrictAntiOn (fun e => Rc { P with εA := e } S) (Ici 0) := by
  intro e₁ he₁ e₂ he₂ h
  have he₁ : (0 : ℝ) ≤ e₁ := he₁
  have h1 : 0 < P.β * P.θ * (1 - P.ρ) := mul_pos (mul_pos hβ hθ) (by linarith)
  simp only [Rc]
  refine mul_lt_mul_of_pos_right (add_lt_add_left ?_ _) hS
  exact div_lt_div_of_pos_left h1 (by linarith) (by linarith)

-- `R_c(S)` is nonincreasing in the diagnosis rate `ε_I ≥ 0` of symptomatic cases, for
-- `β, S ≥ 0`, `ρ ≥ 0` and `γ_I + d_I > 0`.
theorem Rc_antitoneOn_εI (hβ : 0 ≤ P.β) (hρ₀ : 0 ≤ P.ρ) (hγd : 0 < P.γI + P.dI) {S : ℝ}
    (hS : 0 ≤ S) : AntitoneOn (fun e => Rc { P with εI := e } S) (Ici 0) := by
  intro e₁ he₁ e₂ he₂ h
  have he₁ : (0 : ℝ) ≤ e₁ := he₁
  simp only [Rc]
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) hS
  exact div_le_div_of_nonneg_left (mul_nonneg hβ hρ₀) (by linarith) (by linarith)

-- `R_c(S)` is strictly decreasing in `ε_I ≥ 0`, for `β, S, ρ > 0` and `γ_I + d_I > 0`.
theorem Rc_strictAntiOn_εI (hβ : 0 < P.β) (hρ : 0 < P.ρ) (hγd : 0 < P.γI + P.dI) {S : ℝ}
    (hS : 0 < S) : StrictAntiOn (fun e => Rc { P with εI := e } S) (Ici 0) := by
  intro e₁ he₁ e₂ he₂ h
  have he₁ : (0 : ℝ) ≤ e₁ := he₁
  simp only [Rc]
  refine mul_lt_mul_of_pos_right (add_lt_add_right ?_ _) hS
  exact div_lt_div_of_pos_left (mul_pos hβ hρ) (by linarith) (by linarith)

/-! #### The quarantine equilibrium -/

-- For `p + ℓ ≠ 0`, the equilibria with no exposed, infectious, diagnosed or recovered
-- individuals and total population `N` are exactly the quarantine equilibrium.
theorem eq_quarantineEquilibrium_iff (hpℓ : P.p + P.ℓ ≠ 0) (N : ℝ) (x : Fin 7 → ℝ) :
    (field P x = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ ∑ i, x i = N) ↔
      x = quarantineEquilibrium P N := by
  constructor
  · rintro ⟨hf, h2, h3, h4, h5, h6, hN⟩
    have e1 : P.p * x 0 - P.ℓ * x 1 = 0 := by simpa [field] using congrFun hf 1
    rw [Fin.sum_univ_seven, h2, h3, h4, h5, h6] at hN
    have hS : x 0 = P.ℓ * N / (P.p + P.ℓ) := by
      rw [eq_div_iff hpℓ]
      linear_combination e1 + P.ℓ * hN
    have hQ : x 1 = P.p * N / (P.p + P.ℓ) := by
      rw [eq_div_iff hpℓ]
      linear_combination -e1 + P.p * hN
    funext i
    fin_cases i
    · exact hS
    · exact hQ
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · rintro rfl
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · funext i
      fin_cases i <;> simp [field, quarantineEquilibrium] <;> field_simp <;> ring
    · simp [Fin.sum_univ_seven, quarantineEquilibrium]
      field_simp
      ring

-- At the quarantine equilibrium `S₀ = ℓ N / (p + ℓ)`, so `R_c(S₀) = ℓ / (p + ℓ) · R_c(N)`.
theorem Rc_quarantineEquilibrium (P : Parameters) (N : ℝ) :
    Rc P (quarantineEquilibrium P N 0) = P.ℓ / (P.p + P.ℓ) * Rc P N := by
  simp only [Rc, quarantineEquilibrium, Matrix.cons_val_zero]
  ring

-- At the quarantine equilibrium of a population of size `N > 0`, `R_c(S₀)` decreases strictly as
-- the quarantine rate `p ≥ 0` grows, for `ℓ > 0` and `R_c(1) > 0`.
theorem Rc_quarantineEquilibrium_strictAntiOn_p (hk : 0 < Rc P 1) (hℓ : 0 < P.ℓ) {N : ℝ}
    (hN : 0 < N) :
    StrictAntiOn (fun q => Rc { P with p := q } (quarantineEquilibrium { P with p := q } N 0))
      (Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ h
  have hq₁ : (0 : ℝ) ≤ q₁ := hq₁
  change Rc P (quarantineEquilibrium { P with p := q₂ } N 0) <
    Rc P (quarantineEquilibrium { P with p := q₁ } N 0)
  rw [Rc_eq_mul P, Rc_eq_mul P (quarantineEquilibrium _ N 0)]
  refine mul_lt_mul_of_pos_left ?_ hk
  simp only [quarantineEquilibrium, Matrix.cons_val_zero]
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

-- At the quarantine equilibrium of a population of size `N > 0`, `R_c(S₀)` increases strictly
-- with the release rate `ℓ > 0`, for `p > 0` and `R_c(1) > 0`.
theorem Rc_quarantineEquilibrium_strictMonoOn_ℓ (hk : 0 < Rc P 1) (hp : 0 < P.p) {N : ℝ}
    (hN : 0 < N) :
    StrictMonoOn (fun l => Rc { P with ℓ := l } (quarantineEquilibrium { P with ℓ := l } N 0))
      (Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ h
  have hl₁ : (0 : ℝ) < l₁ := hl₁
  change Rc P (quarantineEquilibrium { P with ℓ := l₁ } N 0) <
    Rc P (quarantineEquilibrium { P with ℓ := l₂ } N 0)
  rw [Rc_eq_mul P, Rc_eq_mul P (quarantineEquilibrium _ N 0)]
  refine mul_lt_mul_of_pos_left ?_ hk
  simp only [quarantineEquilibrium, Matrix.cons_val_zero]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 h) (mul_pos hN hp)]

end Proofs

/-! ### The statement -/

/-- **Next-generation matrices, control reproduction number and quarantine equilibrium of the
home-quarantine COVID-19 model.** Let the parameters `P` be admissible
(`Parameters.IsAdmissible`: `β > 0`, `θ ∈ (0, 1)`, `ρ ∈ [0, 1]` and every rate positive), let
`S₀ ≥ 0` be a susceptible level, and write `ℱ = (β S (I + θ A), 0, 0)` for the new infections
(`newInfections`) and `𝒱 = (σ E, -σ (1 - ρ) E + (ε_A + γ_A) A, -σ ρ E + (γ_I + d_I + ε_I) I)` for
the other transfers (`transfers`) in the infected compartments `(E, A, I)`,
`F = [[0, β θ S₀, β S₀], [0, 0, 0], [0, 0, 0]]` (`newInfectionMatrix`),
`V = [[σ, 0, 0], [-σ (1 - ρ), ε_A + γ_A, 0], [-σ ρ, 0, γ_I + d_I + ε_I]]` (`transferMatrix`) and
`R_c(S) = (β θ (1 - ρ) / (ε_A + γ_A) + β ρ / (γ_I + d_I + ε_I)) S` (`Rc`). Then:

1. the infected components of the vector field (`field`) are `E' = ℱ₁ - 𝒱₁`, `A' = ℱ₂ - 𝒱₂` and
   `I' = ℱ₃ - 𝒱₃`, with `ℱ` at the susceptible level `S`; `F` and `V` are the Jacobians of `ℱ`
   and `𝒱` in `(E, A, I)` at the infection-free state with susceptible level `S₀`; `F` is
   entrywise nonnegative and `V` is a nonsingular M-matrix;
2. the next-generation matrix is
   `F V⁻¹ = [[R_c(S₀), β θ S₀ / (ε_A + γ_A), β S₀ / (γ_I + d_I + ε_I)], [0, 0, 0], [0, 0, 0]]`,
   and the control reproduction number `R_c⁰`, the spectral radius of `F V⁻¹`
   (`NextGenerationMatrix.R0`), is its `(1, 1)` entry `R_c(S₀)`;
3. `R_c` is strictly increasing in the susceptible level, so the effective control reproduction
   number `R_c(t) = R_c(S(t))` decreases whenever `S(t)` does, as when home quarantine moves
   susceptible individuals into `Q`;
4. with the other parameters fixed, `R_c(S₀)` is nonincreasing in each diagnosis rate `ε_A ≥ 0`
   and `ε_I ≥ 0`, strictly decreasing in `ε_A` if `S₀ > 0` and `ρ < 1`, and strictly decreasing
   in `ε_I` if `S₀ > 0` and `ρ > 0`;
5. for every `N`, the equilibria with `E = A = I = D = R = 0` and total population `N` are exactly
   the quarantine equilibrium `(ℓ N / (p + ℓ), p N / (p + ℓ), 0, 0, 0, 0, 0)`
   (`quarantineEquilibrium`), where `R_c(ℓ N / (p + ℓ)) = ℓ / (p + ℓ) · R_c(N)`; for `N > 0`,
   with the other parameters fixed, this value decreases strictly as the quarantine rate `p ≥ 0`
   grows and increases strictly with the release rate `ℓ > 0`.

Source: J. Jia, J. Ding, S. Liu, G. Liao, J. Li, B. Duan, G. Wang and R. Zhang, *Modeling the
control of COVID-19: impact of policy interventions and meteorological factors*, Electron. J.
Differential Equations 2020 (2020), No. 23, 1–24 (preprint arXiv:2003.02985), Section 2.1: the
model (2.1), the matrices `F` and `V` and the control reproduction number (2.2), computed by the
next-generation method of P. van den Driessche and J. Watmough, Math. Biosci. 180 (2002) 29–48,
and the effective control reproduction number (2.3). The source writes `λ` for `ℓ`, and `F` at
the susceptible level `S`. Items 3 to 5 are not stated in the source; they follow from (2.2),
(2.3) and the model. -/
theorem control_reproduction_number (P : Parameters) (hP : P.IsAdmissible) {S₀ : ℝ}
    (hS₀ : 0 ≤ S₀) :
    (∀ x : Fin 7 → ℝ,
      field P x 2 = newInfections P (x 0) ![x 2, x 3, x 4] 0 - transfers P ![x 2, x 3, x 4] 0 ∧
      field P x 3 = newInfections P (x 0) ![x 2, x 3, x 4] 1 - transfers P ![x 2, x 3, x 4] 1 ∧
      field P x 4 = newInfections P (x 0) ![x 2, x 3, x 4] 2 - transfers P ![x 2, x 3, x 4] 2) ∧
    HasFDerivAt (newInfections P S₀)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix P S₀))) 0 ∧
    HasFDerivAt (transfers P)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix P))) 0 ∧
    (∀ i j, 0 ≤ newInfectionMatrix P S₀ i j) ∧ (transferMatrix P).IsNonsingularMMatrix ∧
    newInfectionMatrix P S₀ * (transferMatrix P)⁻¹ =
      !![Rc P S₀, P.β * P.θ * S₀ / (P.εA + P.γA), P.β * S₀ / (P.γI + P.dI + P.εI);
        0, 0, 0; 0, 0, 0] ∧
    NextGenerationMatrix.R0 (newInfectionMatrix P S₀) (transferMatrix P) = Rc P S₀ ∧
    StrictMono (Rc P) ∧
    AntitoneOn (fun e => Rc { P with εA := e } S₀) (Ici 0) ∧
    AntitoneOn (fun e => Rc { P with εI := e } S₀) (Ici 0) ∧
    (0 < S₀ → P.ρ < 1 → StrictAntiOn (fun e => Rc { P with εA := e } S₀) (Ici 0)) ∧
    (0 < S₀ → 0 < P.ρ → StrictAntiOn (fun e => Rc { P with εI := e } S₀) (Ici 0)) ∧
    (∀ (N : ℝ) (x : Fin 7 → ℝ),
      (field P x = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ ∑ i, x i = N) ↔
        x = quarantineEquilibrium P N) ∧
    (∀ N : ℝ, Rc P (quarantineEquilibrium P N 0) = P.ℓ / (P.p + P.ℓ) * Rc P N) ∧
    (∀ N : ℝ, 0 < N →
      StrictAntiOn
        (fun q => Rc { P with p := q } (quarantineEquilibrium { P with p := q } N 0)) (Ici 0) ∧
      StrictMonoOn
        (fun l => Rc { P with ℓ := l } (quarantineEquilibrium { P with ℓ := l } N 0))
        (Ioi 0)) := by
  have ha : 0 < P.εA + P.γA := add_pos hP.εA_pos hP.γA_pos
  have hc : 0 < P.γI + P.dI + P.εI := by linarith [hP.γI_pos, hP.dI_pos, hP.εI_pos]
  have hγd : 0 < P.γI + P.dI := add_pos hP.γI_pos hP.dI_pos
  have hk := Rc_one_pos hP.β_pos hP.θ_pos hP.ρ_nonneg hP.ρ_le_one ha hc
  exact ⟨field_infected P, hasFDerivAt_newInfections P S₀, hasFDerivAt_transfers P,
    newInfectionMatrix_nonneg hP.β_pos.le hP.θ_pos.le hS₀,
    transferMatrix_isNonsingularMMatrix hP.σ_pos hP.ρ_nonneg hP.ρ_le_one ha hc,
    newInfectionMatrix_mul_inv hP.σ_pos.ne' ha.ne' hc.ne' S₀,
    R0_eq hP.σ_pos.ne' hP.β_pos.le hP.θ_pos.le hP.ρ_nonneg hP.ρ_le_one ha hc hS₀,
    Rc_strictMono hP.β_pos hP.θ_pos hP.ρ_nonneg hP.ρ_le_one ha hc,
    Rc_antitoneOn_εA hP.β_pos.le hP.θ_pos.le hP.ρ_le_one hP.γA_pos hS₀,
    Rc_antitoneOn_εI hP.β_pos.le hP.ρ_nonneg hγd hS₀,
    fun hS hρ => Rc_strictAntiOn_εA hP.β_pos hP.θ_pos hρ hP.γA_pos hS,
    fun hS hρ => Rc_strictAntiOn_εI hP.β_pos hρ hγd hS,
    eq_quarantineEquilibrium_iff (add_pos hP.p_pos hP.ℓ_pos).ne', Rc_quarantineEquilibrium P,
    fun N hN => ⟨Rc_quarantineEquilibrium_strictAntiOn_p hk hP.ℓ_pos hN,
      Rc_quarantineEquilibrium_strictMonoOn_ℓ hk hP.p_pos hN⟩⟩

end Domains.Biology.Epidemiology.HomeQuarantineCOVID
