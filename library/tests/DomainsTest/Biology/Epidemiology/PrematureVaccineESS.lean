/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PrematureVaccineESS

/-!
# Tests for evolutionarily stable responses to a premature vaccine

Witnesses for `essas_classification`, `isESSAS_of_one_lt`, `endemic_susceptible_eq` and
`endemic_susceptible_ne_inv_rho`, with the follow-the-crowd shape `s = ψ` (`q̃ = β ψ`) unless
stated:

* the rates `λ = 6`, `r = b = ν = 1`, `d = d_e = 0` give `ρ = 3`, `μ = 1`, `μ ρ = 3 > μ + 1` and
  `(θ_E, ψ_E) = (1/3, 1/3)`, an equilibrium of the full-vaccination response with `η = 3/7`;
* with the costs `c_{v_1} = c_{v_2} = c̄_{v_2} = 1`, `c_{I_1} = 6`, `c_{I_2} = 0`, `h_m = -14/5 < 0`
  and `h(θ_E, ψ_E) = -2 < 0`: the policy `β = 6` (`q̃(θ_E, ψ_E) = 2`) is an ESS-AS at `(θ_E, ψ_E)`,
  so some policy satisfies conditions (i) and (ii), and the non-vaccinating policy is no ESS-AS;
* with `c_{I_1} = 1` instead, `h_m = 6/5 > 0`, and the non-vaccinating policy is an ESS-AS;
* the rates `λ = r = b = ν = 1`, `d = d_e = 0` give `ρ = 1/2 < 1`, and the non-vaccinating policy
  is an ESS-AS;
* the rates `λ = 3`, `r = b = ν = 1`, `d = d_e = 0` give `μ ρ = 3/2 < μ + 1`: the policy `β = 3`
  has an attractor at `(0, 1/2)`, at which the disease is eradicated, and so has the policy
  `β = 5` of the free-riding shape `s = ψ (1 - ψ)` (`5 > (μ + 1)² / μ = 4`); with the costs
  above (`h_m = -1 < 0`) no policy `π(β)` with `β ≥ 0` is an ESS-AS;
* with `d_e = 1`, the zero of the `θ`-equation at `θ = 1/2` is `φ = 5/12`, not `1 / ρ = 1/2`;
  with `d_e = 0`, the zero at `θ = 1/3` is `φ = 1/3 = 1 / ρ`.
-/

open Set

namespace DomainsTest.Biology.Epidemiology.PrematureVaccineESS

open Domains.Biology.Epidemiology.PrematureVaccineESS

-- The rates `λ = 6`, `r = b = ν = 1`, `d = d_e = 0`.
noncomputable def P₂ : Params := ⟨6, 1, 1, 0, 0, 1⟩

-- The costs `c_{v_1} = c_{v_2} = c̄_{v_2} = 1`, `c_{I_1} = 6`, `c_{I_2} = 0`.
noncomputable def C₂ : Costs := ⟨1, 1, 1, 6, 0⟩

-- The follow-the-crowd shape `s = ψ`.
def fc : ℝ → ℝ → ℝ := fun _ ψ => ψ

-- The follow-the-crowd shape is continuous.
theorem fc_continuous : Continuous (Function.uncurry fc) := continuous_snd

-- The follow-the-crowd shape vanishes at `ψ = 0`.
theorem fc_zero (θ : ℝ) : fc θ 0 = 0 := rfl

/-- `ρ = 6 / (1 + 1) = 3`. -/
example : rho P₂ = 3 := by norm_num [rho, P₂]

/-- `μ = 1 / 1 = 1`. -/
example : mu P₂ = 1 := by norm_num [mu, P₂]

-- `ρ = 3` for the rates of `P₂`.
theorem rho_P₂ : rho P₂ = 3 := by norm_num [rho, P₂]

-- `μ = 1` for the rates of `P₂`.
theorem mu_P₂ : mu P₂ = 1 := by norm_num [mu, P₂]

-- `θ_E = 1/3` for the rates of `P₂`.
theorem thetaE_P₂ : thetaE P₂ = 1 / 3 := by norm_num [thetaE, rho_P₂, mu_P₂]

-- `ψ_E = 1/3` for the rates of `P₂`.
theorem psiE_P₂ : psiE P₂ = 1 / 3 := by norm_num [psiE, rho_P₂, mu_P₂]

/-- `p_I(1/3) = 2 / 3`. -/
example : infectionRisk P₂ (1 / 3) = 2 / 3 := by norm_num [infectionRisk, P₂]

/-- The side-effect cost is `c̄_{v_2}` at `ψ = 0` and `min {1, 1 / (1/3)} = 1` at `ψ = 1/3`. -/
example : sideEffectCost C₂ 0 = 1 ∧ sideEffectCost C₂ (1 / 3) = 1 := by
  norm_num [sideEffectCost, C₂]

/-- The perceived infection cost at `θ = 1/3` is `(2/3) · 6 = 4`. -/
example : infectionCost P₂ C₂ (1 / 3) = 4 := by norm_num [infectionCost, infectionRisk, P₂, C₂]

-- `h(1/3, 1/3) = 1 + 1 - (2/3) · 6 = -2`.
theorem incentive_E : incentive P₂ C₂ (1 / 3) (1 / 3) = -2 := by
  norm_num [incentive, sideEffectCost, infectionCost, infectionRisk, P₂, C₂]

-- `h_m = 1 + 1 - p_I(2/3) · 6 = -14/5`.
theorem hm_P₂ : hm P₂ C₂ = -14 / 5 := by
  rw [hm, rho_P₂]
  norm_num [incentive, sideEffectCost, infectionCost, infectionRisk, P₂, C₂]

/-- `h_m = 1 + 1 - p_I(2/3) · 6 = -14/5`. -/
example : hm P₂ C₂ = -14 / 5 := hm_P₂

/-- The utility at `(θ_E, ψ_E)` is `-2 q + 4`. -/
example (q : ℝ) : utility P₂ C₂ q (1 / 3) (1 / 3) = -2 * q + 4 := by
  rw [utility, incentive_E]
  norm_num [infectionCost, infectionRisk, P₂, C₂]
  ring

/-- With `h(θ_E, ψ_E) = -2 < 0`, the unique best response is to vaccinate. -/
example : bestResponses P₂ C₂ (1 / 3) (1 / 3) = {1} :=
  bestResponses_eq_one (by rw [incentive_E]; norm_num)

/-- Without infection (`θ = 0`) the incentive is `2 > 0`, and the unique best response is `0`. -/
example : bestResponses P₂ C₂ 0 (1 / 3) = {0} :=
  bestResponses_eq_zero (by norm_num [incentive, sideEffectCost, infectionCost, infectionRisk,
    P₂, C₂])

/-- The response of `π(6)` at `(θ_E, ψ_E)` is `min {2, 1} = 1`, and a fraction `1/2` of mutants
vaccinating with probability `0` halves it. -/
example : response fc 6 (1 / 3) (1 / 3) = 1 ∧
    mixResponse (response fc 6) 0 (1 / 2) (1 / 3) (1 / 3) = 1 / 2 := by
  norm_num [response, mixResponse, fc]

/-- `ϱ(1/3, 1/3) = 1 + 6/9 + 1/3 + 1/3 = 7/3`. -/
example : rate P₂ (1 / 3) (1 / 3) = 7 / 3 := by norm_num [rate, P₂]

/-- The state `(1/2, 0, 1)` moves under the non-vaccinating response: its `θ`-component is
`(1/2) / (1 · 7/2) · (3 - 2) = 1/7`. -/
example : field P₂ (fun _ _ => 0) ![1 / 2, 0, 1] 0 = 1 / 7 := by norm_num [field, rate, P₂]

-- The state `(θ_E, ψ_E, η) = (1/3, 1/3, 3/7)`.
noncomputable def xE : Fin 3 → ℝ := ![1 / 3, 1 / 3, 3 / 7]

-- `(1/3, 1/3, 3/7)` is an equilibrium of the full-vaccination response.
theorem field_xE : field P₂ (fun _ _ => 1) xE = 0 := by
  funext i
  fin_cases i <;> norm_num [field, rate, xE, P₂]

/-- `(1/3, 1/3, 3/7)` lies in the state region. -/
example : xE ∈ region := by norm_num [region, xE]

/-- The constant path at the equilibrium `(1/3, 1/3, 3/7)` of the full-vaccination response is a
forward solution. -/
example : IsSolution P₂ (fun _ _ => 1) (fun _ => xE) := fun t _ => by
  rw [field_xE]
  exact hasDerivAt_const t xE

-- `π(6)` is an ESS-AS at a state with fractions `(θ_E, ψ_E)` (`isESSAS_of_one_lt`).
theorem essas_P₂ : ∃ x, IsESSAS P₂ C₂ (response fc 6) x ∧ x 0 = thetaE P₂ ∧ x 1 = psiE P₂ :=
  isESSAS_of_one_lt P₂ C₂ (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) rfl (by norm_num [C₂]) (by norm_num [C₂])
    fc_continuous (by rw [rho_P₂, mu_P₂]; norm_num)
    (by rw [thetaE_P₂, psiE_P₂, incentive_E]; norm_num)
    (by rw [thetaE_P₂, psiE_P₂]; norm_num [fc])

/-- `π(6)` is an ESS-AS and has an attractor at `(θ_E, ψ_E) = (1/3, 1/3)`. -/
example : ∃ x, IsESSAS P₂ C₂ (response fc 6) x ∧ IsAttractor P₂ (response fc 6) x ∧
    x 0 = 1 / 3 ∧ x 1 = 1 / 3 := by
  obtain ⟨x, hx, hx0, hx1⟩ := essas_P₂
  exact ⟨x, hx, hx.1, by rw [hx0, thetaE_P₂], by rw [hx1, psiE_P₂]⟩

/-- With `ρ = 3 > 1` and `h_m < 0`, an ESS-AS exists, so some `π(β*)` satisfies conditions (i)
and (ii). -/
example : ∃ β, 0 < β ∧ ∃ x, IsAttractor P₂ (response fc β) x ∧ x 0 = thetaE P₂ ∧
    x 1 = psiE P₂ ∧ response fc β (thetaE P₂) (psiE P₂) = 1 ∧ β * fc (thetaE P₂) (psiE P₂) ≠ 1 ∧
    mu P₂ + 1 < mu P₂ * rho P₂ ∧ incentive P₂ C₂ (thetaE P₂) (psiE P₂) < 0 := by
  have hC := essas_classification P₂ C₂ (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fc fc_continuous fc_zero rfl
  obtain ⟨x, hx, -, -⟩ := essas_P₂
  exact (hC.2.2.1 (by rw [rho_P₂]; norm_num) (by rw [hm_P₂]; norm_num)).1.1
    ⟨6, by norm_num, x, hx⟩

/-- With `ρ = 3 > 1` and `h_m < 0`, the non-vaccinating policy is no ESS-AS. -/
example : ¬ ∃ x, IsESSAS P₂ C₂ (response fc 0) x := by
  rintro ⟨x, hx⟩
  have hC := essas_classification P₂ C₂ (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fc fc_continuous fc_zero rfl
  have h := (hC.2.2.1 (by rw [rho_P₂]; norm_num) (by rw [hm_P₂]; norm_num)).2 0 le_rfl x hx
  norm_num [response] at h

-- The costs of `C₂` with `c_{I_1} = 1`.
noncomputable def C₃ : Costs := ⟨1, 1, 1, 1, 0⟩

/-- With `c_{I_1} = 1`, `h_m = 2 - 4/5 = 6/5 > 0`, and the non-vaccinating policy is an
ESS-AS. -/
example : ∃ x, IsESSAS P₂ C₃ (response fc 0) x := by
  have hm3 : 0 < hm P₂ C₃ := by
    rw [hm, rho_P₂]
    norm_num [incentive, sideEffectCost, infectionCost, infectionRisk, P₂, C₃]
  exact (essas_classification P₂ C₃ (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [C₃]) (by norm_num [C₃])
    (by norm_num [C₃]) fc fc_continuous fc_zero rfl).2.1
    (Or.inr ⟨by rw [rho_P₂]; norm_num, hm3⟩)

-- The rates `λ = r = b = ν = 1`, `d = d_e = 0`.
noncomputable def P₁ : Params := ⟨1, 1, 1, 0, 0, 1⟩

/-- With `ρ = 1/2 < 1`, the non-vaccinating policy is an ESS-AS. -/
example : ∃ x, IsESSAS P₁ C₂ (response fc 0) x :=
  (essas_classification P₁ C₂ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fc fc_continuous fc_zero rfl).2.1 (Or.inl (by norm_num [rho, P₁]))

-- The rates `λ = 3`, `r = b = ν = 1`, `d = d_e = 0`.
noncomputable def P₄ : Params := ⟨3, 1, 1, 0, 0, 1⟩

/-- With `μ ρ = 3/2 < μ + 1 = 2`, the policy `π(3)` (`q̃(0, 1/2) = 3/2 > 1`) has an attractor at
`(0, 1/(1 + μ)) = (0, 1/2)`, at which the disease is eradicated. -/
example : ∃ x, IsAttractor P₄ (response fc 3) x ∧ x 0 = 0 ∧ x 1 = 1 / 2 := by
  obtain ⟨x, hx, hx0, hx1⟩ := (essas_classification P₄ C₂ (by norm_num [P₄]) (by norm_num [P₄])
    (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fc fc_continuous fc_zero rfl).2.2.2 (by norm_num [mu, rho, P₄]) 3
    (by norm_num [mu, P₄, fc])
  exact ⟨x, hx, hx0, by rw [hx1]; norm_num [mu, P₄]⟩

-- The free-riding shape `s = ψ (1 - ψ)`.
def fr : ℝ → ℝ → ℝ := fun _ ψ => ψ * (1 - ψ)

-- The free-riding shape is continuous.
theorem fr_continuous : Continuous (Function.uncurry fr) :=
  continuous_snd.mul (continuous_const.sub continuous_snd)

-- The free-riding shape vanishes at `ψ = 0`.
theorem fr_zero (θ : ℝ) : fr θ 0 = 0 := by simp [fr]

/-- With `μ ρ = 3/2 < μ + 1 = 2`, the policy `π(5)` of the free-riding shape
(`q̃(0, 1/2) = 5/4 > 1`, as `5 > (μ + 1)² / μ = 4`) has an attractor at `(0, 1/2)`. -/
example : ∃ x, IsAttractor P₄ (response fr 5) x ∧ x 0 = 0 ∧ x 1 = 1 / 2 := by
  obtain ⟨x, hx, hx0, hx1⟩ := (essas_classification P₄ C₂ (by norm_num [P₄]) (by norm_num [P₄])
    (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fr fr_continuous fr_zero rfl).2.2.2 (by norm_num [mu, rho, P₄]) 5
    (by norm_num [mu, P₄, fr])
  exact ⟨x, hx, hx0, by rw [hx1]; norm_num [mu, P₄]⟩

-- `ρ = 3/2` for the rates of `P₄`.
theorem rho_P₄ : rho P₄ = 3 / 2 := by norm_num [rho, P₄]

/-- With the rates of `P₄` and the costs of `C₂`, `ρ = 3/2 > 1` and
`h_m = 1 + 1 - p_I(1/3) · 6 = -1 < 0`, but `θ_E = -1/3 < 0` (`μ ρ < μ + 1`): no policy is an
ESS-AS. -/
example : ¬ ∃ β, 0 ≤ β ∧ ∃ x, IsESSAS P₄ C₂ (response fc β) x := by
  rintro ⟨β, hβ, x, hx⟩
  have hC := essas_classification P₄ C₂ (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [P₄])
    (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [C₂]) (by norm_num [C₂])
    (by norm_num [C₂]) fc fc_continuous fc_zero rfl
  have hm4 : hm P₄ C₂ < 0 := by
    rw [hm, rho_P₄]
    norm_num [incentive, sideEffectCost, infectionCost, infectionRisk, P₄, C₂]
  have h := (hC.2.2.1 (by rw [rho_P₄]; norm_num) hm4).2 β hβ x hx
  have hθ : thetaE P₄ = -1 / 3 := by
    rw [thetaE, rho_P₄]
    norm_num [mu, P₄]
  linarith [h.2.2.2]

-- The rates `λ = 6`, `r = b = ν = 1`, `d = 0`, `d_e = 1`.
noncomputable def P₅ : Params := ⟨6, 1, 1, 0, 1, 1⟩

/-- With `d_e = 1`, at `θ = 1/2` the zero of the `θ`-equation is
`φ = (1 + 1 + 1 - 1/2) / 6 = 5/12`, which is not `1 / ρ = 3/6`. -/
example : (1 / 2 : ℝ) * ((1 - 1 / 2 - 1 / 12) * P₅.lam - P₅.r - P₅.de - (P₅.b - P₅.de * (1 / 2))) =
      0 ∧ (P₅.r + P₅.b + P₅.de - P₅.de * (1 / 2)) / P₅.lam ≠ 1 / rho P₅ := by
  have h := endemic_susceptible_ne_inv_rho P₅ (by norm_num [P₅]) (by norm_num [P₅])
    (θ := 1 / 2) (ψ := 1 / 12) (by norm_num)
  refine ⟨h.1.2 (by norm_num [P₅]), h.2⟩

/-- With `d_e = 1`, the `θ`-equation vanishes at `(θ, ψ) = (1/2, 1/12)`, so by
`endemic_susceptible_eq` the susceptible fraction there is `(1 + 1 + 1 - 1/2) / 6 = 5/12`. -/
example : 1 - 1 / 2 - 1 / 12 = (P₅.r + P₅.b + P₅.de - P₅.de * (1 / 2)) / P₅.lam :=
  endemic_susceptible_eq P₅ (by norm_num [P₅]) (by norm_num)
    (by norm_num [P₅])

/-- Without excess deaths (`d_e = 0`, `ρ = 3`), the `θ`-equation vanishes at
`(θ, ψ) = (1/3, 1/3)`, and `endemic_susceptible_eq` gives the susceptible fraction
`1/3 = 1 / ρ`. -/
example : 1 - 1 / 3 - 1 / 3 = 1 / rho P₂ := by
  have h := endemic_susceptible_eq P₂ (θ := 1 / 3) (ψ := 1 / 3) (by norm_num [P₂]) (by norm_num)
    (by norm_num [P₂])
  rw [h, rho_P₂]
  norm_num [P₂]

end DomainsTest.Biology.Epidemiology.PrematureVaccineESS
