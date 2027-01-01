/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Vector bias and insecticide-treated nets in a malaria model

The state records susceptible and infectious humans, then susceptible and infectious mosquitoes.
The transmission parameter `p₂` varies independently of the fixed parameters. The disease-free
state is an equilibrium, and two distinct endemic states can coexist below the threshold.
-/

public section

noncomputable section

namespace Domains.Biology.Epidemiology.VectorBiasMalaria

/-- **Parameters of the vector-bias bed-net malaria model.**
Fixed parameters of the malaria model. Human and mosquito recruitment rates are
$\Lambda_h,\Lambda_v$. The human rates are natural mortality $\mu$, disease mortality $\alpha$
and recovery $\delta$. The transmission factor to humans is $p_1$. Mosquitoes bite infectious
and susceptible humans with probabilities $p$ and $q$, with $0<q\le p\le 1$. Bed-net use
$b\in[0,1]$ modifies the biting rate between $\beta_{\max}$ and $\beta_{\min}$ and adds
$b\eta_{\rm bn}$ to natural mosquito mortality $\eta_{\rm nat}$. All rates and $p_1$ are
positive. The positive transmission factor to mosquitoes $p_2$ is supplied separately.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (1)–(2)) (not read; unverified)][buonomo2013malaria]. -/
structure Params where
  /-- Human recruitment. -/
  Λh : ℝ
  /-- Mosquito recruitment. -/
  Λv : ℝ
  /-- Natural human mortality. -/
  μ : ℝ
  /-- Disease-induced human mortality. -/
  α : ℝ
  /-- Human recovery. -/
  δ : ℝ
  /-- Transmission factor to humans. -/
  p₁ : ℝ
  /-- Biting probability for an infectious human. -/
  p : ℝ
  /-- Biting probability for a susceptible human. -/
  q : ℝ
  /-- Natural mosquito mortality. -/
  ηNat : ℝ
  /-- Additional mosquito mortality at full bed-net use. -/
  ηBn : ℝ
  /-- Biting rate without bed nets. -/
  βMax : ℝ
  /-- Biting rate at full bed-net use. -/
  βMin : ℝ
  /-- Bed-net use. -/
  b : ℝ
  /-- Positive recruitment, human rates and transmission factor. -/
  positive : 0 < Λh ∧ 0 < Λv ∧ 0 < μ ∧ 0 < α ∧ 0 < δ ∧ 0 < p₁
  /-- Both probabilities are positive and their ratio is at least one. -/
  bias : 0 < q ∧ q ≤ p ∧ p ≤ 1
  /-- Positive mortality and biting rates. -/
  rates : 0 < ηNat ∧ 0 < ηBn ∧ 0 < βMax ∧ 0 < βMin
  /-- Both endpoints are allowed. -/
  usage : b ∈ Set.Icc (0 : ℝ) 1

namespace Params

/-- **Mosquito death rate under bed nets.**
Mosquito death rate $\eta=\eta_{\rm nat}+\eta_{\rm bn}b$ at bed-net usage $b$.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (1)) (not read; unverified)][buonomo2013malaria]. -/
def mosquitoDeathRate (P : Params) : ℝ := P.ηNat + P.ηBn * P.b

/-- **Mosquito biting rate under bed nets.**
Biting rate $\beta=\beta_{\max}-b(\beta_{\max}-\beta_{\min})$ at bed-net usage $b$.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (2)) (not read; unverified)][buonomo2013malaria]. -/
def bitingRate (P : Params) : ℝ := P.βMax - P.b * (P.βMax - P.βMin)

/-- **Force of malaria infection in humans under vector bias.**
Human force of infection $p_1\beta I_v/(\pi I_h+S_h)$ at $(S_h,I_h,S_v,I_v)$, with
vector bias $\pi=p/q$. Division by zero gives zero outside the positive-human domain.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (2)) (not read; unverified)][buonomo2013malaria]. -/
def humanForce (P : Params) (x : Fin 4 → ℝ) : ℝ :=
  P.p₁ * P.bitingRate * x 3 / (P.p / P.q * x 1 + x 0)

/-- **Vector field of the vector-bias bed-net malaria model.**
The malaria vector field at $(S_h,I_h,S_v,I_v)$ for transmission factor $p_2$. With
$\pi=p/q$, the infection rates are $\lambda_h=p_1\beta I_v/(\pi I_h+S_h)$ and
$\lambda_v=\pi p_2\beta I_h/(\pi I_h+S_h)$, both zero when the denominator vanishes.
The four derivatives are $\Lambda_h-\lambda_h S_h-\mu S_h+\delta I_h$,
$\lambda_h S_h-(\alpha+\mu+\delta) I_h$, $\Lambda_v-\lambda_v S_v-\eta S_v$ and
$\lambda_v S_v-\eta I_v$, respectively.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (1)–(2)) (not read; unverified)][buonomo2013malaria]. -/
def field (P : Params) (p₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let π := P.p / P.q
  let vectorForce := π * p₂ * P.bitingRate * x 1 / (π * x 1 + x 0)
  ![P.Λh - P.humanForce x * x 0 - P.μ * x 0 + P.δ * x 1,
    P.humanForce x * x 0 - (P.α + P.μ + P.δ) * x 1,
    P.Λv - vectorForce * x 2 - P.mosquitoDeathRate * x 2,
    vectorForce * x 2 - P.mosquitoDeathRate * x 3]

/-- **Basic reproduction number of the bed-net malaria model.**
The basic reproduction number for transmission factor $p_2$ in the full human–mosquito–human
cycle convention is $\pi p_1 p_2 \mu\Lambda_v\beta^2/(\Lambda_h\eta^2\alpha_0)$, where
$\pi=p/q$ and $\alpha_0=\alpha+\mu+\delta$.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (6)) (not read; unverified)][buonomo2013malaria]. -/
def reproductionNumber (P : Params) (p₂ : ℝ) : ℝ :=
  P.p / P.q * P.p₁ * p₂ * P.μ * P.Λv * P.bitingRate ^ 2 /
    (P.Λh * P.mosquitoDeathRate ^ 2 * (P.α + P.μ + P.δ))

/-- **Disease-free state of the bed-net malaria model.**
The infection-free state has $\Lambda_h/\mu$ susceptible humans and $\Lambda_v/\eta$
susceptible mosquitoes, with both infectious compartments empty.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, Theorem 2.1) (not read; unverified)][buonomo2013malaria]. -/
def diseaseFree (P : Params) : Fin 4 → ℝ := ![P.Λh / P.μ, 0, P.Λv / P.mosquitoDeathRate, 0]

/-- **The disease-free malaria state is an equilibrium.**
The infection-free state is an equilibrium for every transmission factor $p_2$,
even without restricting its sign.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, (1)–(2)) (not read; unverified)][buonomo2013malaria] for the model; the identity
for arbitrary real $p_2$ is derived here. -/
theorem field_diseaseFree (P : Params) (p₂ : ℝ) : P.field p₂ P.diseaseFree = 0 := by
  have hμ := P.positive.2.2.1.ne'
  have hη : P.mosquitoDeathRate ≠ 0 := (add_pos_of_pos_of_nonneg P.rates.1
    (mul_nonneg P.rates.2.1.le P.usage.1)).ne'
  funext i
  fin_cases i <;> simp [field, humanForce, diseaseFree, mul_div_cancel₀ _ hμ, mul_div_cancel₀ _ hη]

/-- **Endemic equilibria of the bed-net malaria model.**
Endemic equilibria at transmission factor $p_2$ are zeros of the malaria vector field
with all four populations strictly positive.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, Theorem 2.2) (not read; unverified)][buonomo2013malaria]. -/
def endemic (P : Params) (p₂ : ℝ) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ P.field p₂ x = 0}

/-- **Quadratic coefficients for the endemic human force of infection.**
Coefficients in descending order for the quadratic in the human force of infection. For
$\pi=p/q$, $\alpha_0=\alpha+\mu+\delta$ and transmission factor $p_2$, these are
$A_0=\eta\Lambda_h\pi^2(\eta+p_2\beta)$,
$B_0=\pi[\eta\alpha_0\Lambda_h(2\eta+p_2\beta)-p_1p_2\beta^2\Lambda_v(\alpha+\mu)]$
and $C_0=\eta^2\alpha_0^2\Lambda_h(1-R_0)$.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, Theorem 2.2) (not read; unverified)][buonomo2013malaria]. -/
def coefficients (P : Params) (p₂ : ℝ) : ℝ × ℝ × ℝ :=
  let π := P.p / P.q
  let α₀ := P.α + P.μ + P.δ
  let η := P.mosquitoDeathRate
  let β := P.bitingRate
  (η * P.Λh * π ^ 2 * (η + p₂ * β),
   π * (η * α₀ * P.Λh * (2 * η + p₂ * β) - P.p₁ * p₂ * β ^ 2 * P.Λv * (P.α + P.μ)),
   η ^ 2 * α₀ ^ 2 * P.Λh * (1 - P.reproductionNumber p₂))

/-- **Two endemic malaria equilibria below the reproduction threshold.**
Two distinct endemic equilibria can coexist at $R_0<1$ with $C_0>0$, $B_0<0$ and
$B_0^2>4A_0C_0$ for the human-force quadratic. The transmission factor $p_2$ is positive.

Source: [B. Buonomo, *Analysis of a malaria model with mosquito host choice and bed-net control*
(2013, §2, Theorem 2.2) (not read; unverified)][buonomo2013malaria] for the criterion;
the example is derived here. -/
theorem exists_subcritical_pair :
    ∃ (P : Params) (p₂ : ℝ), 0 < p₂ ∧ P.reproductionNumber p₂ < 1 ∧
      (let (A, B, C) := P.coefficients p₂
       0 < C ∧ B < 0 ∧ 0 < B ^ 2 - 4 * A * C) ∧
      ∃ x ∈ P.endemic p₂, ∃ y ∈ P.endemic p₂, x ≠ y := by
  let P : Params := ⟨1, 6, 1, 6, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1, 3 / 2, 1 / 2, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num [Set.mem_Icc]⟩
  refine ⟨P, 1, zero_lt_one, ?_, ?_, ![8 / 15, 1 / 15, 27 / 5, 3 / 5], ⟨?_, ?_⟩,
    ![1 / 8, 1 / 8, 4, 2], ⟨?_, ?_⟩, ?_⟩
  · norm_num [reproductionNumber, mosquitoDeathRate, bitingRate, P]
  · norm_num [coefficients, reproductionNumber, mosquitoDeathRate, bitingRate, P]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [field, humanForce, mosquitoDeathRate, bitingRate, P]
  · intro i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> norm_num [field, humanForce, mosquitoDeathRate, bitingRate, P]
  · intro h
    have := congrFun h 0
    norm_num at this

end Params

end Domains.Biology.Epidemiology.VectorBiasMalaria
