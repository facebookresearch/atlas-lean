/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibrating the transmission rate of a *Plasmodium vivax* model from observed incidence

The model of Champagne et al. (2022) splits a population into proportions $I_L$ (blood- and
liver-stage infection), $I_0$ (blood stage only), $S_L$ (liver stage only) and $S_0$ (neither).
New infections arise at rate $\lambda I + \delta$, where $I = I_L + I_0$, $\lambda$ is the
transmission rate and $\delta$ the importation rate; a proportion $\alpha$ of new infections is
effectively treated, of which a proportion $\beta$ also receives radical cure. Relapses occur at
rate $f$, blood-stage clearance at rate $r$ and liver-stage clearance at rate $\gamma_L$.

When $\alpha \ne 1$, $r \ne 0$, $\rho \ne 0$ and $I^* = h(1 - \alpha)/(\rho r) \ne 1$, the
observed incidence $h$ and the observed proportion $p$ of imported cases determine the prevalence
$I^*$ and the importation rate $\delta$ of every equilibrium consistent with them whose
proportions sum to $1$, and its transmission rate $\lambda$ is a root of an explicit polynomial
$P$ of degree at most three.

## Main definitions

* `field`: the right-hand side of the model's equations (1)–(4).
* `observedIncidence`, `calibratedPrevalence`, `calibratedImportation`: $h$, and $I^*$ and
  $\delta$ computed from the observations (Eqs. (12) and (13)).
* `IsCalibratedEquilibrium`: an equilibrium consistent with the observed $h$ and $p$.
* `State.Nonneg`: a state whose four proportions are nonnegative.
* `calibrationPoly`: the polynomial $P(\lambda)$ of Eq. (17) and Theorem 1, of degree at most
  three.
* `nextGenF`, `nextGenV`, `reproductionNumberControl`, `basicReproductionNumber`: the
  next-generation matrices of Section 2.2 and the reproduction numbers $R_c$ and $R_0$.

## Main results

* `IsEquilibrium.infected_eq_calibratedPrevalence`: Eq. (12).
* `eq_calibratedImportation_iff`, `calibratedImportation_eq`: Eq. (13).
* `IsEquilibrium.eval_calibrationPoly`: for $\alpha \ne 1$, the transmission rate of every
  equilibrium whose proportions sum to $1$ is a root of $P$ (Eqs. (14)–(17)).
* `IsCalibratedEquilibrium.lam_eq_of_pos`, `IsCalibratedEquilibrium.lam_eq_of_nonneg`: the two
  clauses of the source's Theorem 1 make the calibrated transmission rate unique.
* `reproductionNumberControl_eq`, `basicReproductionNumber_eq`: Eqs. (5) and (6).

The source's Theorem 1, with the uniqueness it implies, is stated in
`WantedExt.Biology.Epidemiology.VivaxTransmissionCalibrationWanted`.

## Implementation notes

The source computes $R_c$ symbolically. Here $F = u w^{\mathsf T}$ has rank at most one, so the
spectrum
of $F V^{-1} = u (w^{\mathsf T} V^{-1})$ over $\mathbb C$ is $\{0, w^{\mathsf T} V^{-1} u\}$, and
$V^{-1} u$ is computed by solving $V y = u$.

## References

* C. Champagne, M. Gerhards, J. Lana, B. García Espinosa, C. Bradley, O. González,
  J. M. Cohen, A. Le Menach, M. T. White, E. Pothin, *Using observed incidence to calibrate the
  transmission level of a mathematical model for Plasmodium vivax dynamics including case
  management and importation*, Math. Biosci. 343 (2022) 108750,
  <https://doi.org/10.1016/j.mbs.2021.108750>, Table 1, Eqs. (1)–(17) and Sections 2–3.
-/

@[expose] public section

open Polynomial Matrix

namespace Domains.Biology.Epidemiology.VivaxTransmissionCalibration

/-- The parameters of the model other than the transmission rate $\lambda$ and the importation
rate $\delta$: the blood-stage clearance rate $r$, the liver-stage clearance rate $\gamma_L$,
the relapse frequency $f$, the proportion $\alpha$ of new infections that are effectively
treated and the proportion $\beta$ of treated infections that also receive radical cure. The
source's Table 1 takes $r, \gamma_L, f \ge 0$ and $\alpha, \beta \in [0, 1]$; each result below
states the conditions it uses.

Source: Champagne et al. (2022), Table 1. -/
structure Params where
  /-- The blood-stage clearance rate $r$. -/
  r : ℝ
  /-- The liver-stage clearance rate $\gamma_L$. -/
  γL : ℝ
  /-- The relapse frequency $f$. -/
  f : ℝ
  /-- The proportion $\alpha$ of new infections that are effectively treated. -/
  α : ℝ
  /-- The proportion $\beta$ of effectively treated infections that also receive radical cure. -/
  β : ℝ

/-- A state of the model: the proportions $I_L$ of individuals with blood- and liver-stage
parasites, $I_0$ with blood-stage parasites only, $S_L$ with liver-stage parasites only and
$S_0$ with neither.

Source: Champagne et al. (2022), Section 2.1 and Table 1. -/
structure State where
  /-- The proportion $I_L$ infected in the blood and the liver. -/
  IL : ℝ
  /-- The proportion $I_0$ infected in the blood only. -/
  I0 : ℝ
  /-- The proportion $S_L$ carrying liver-stage parasites only. -/
  SL : ℝ
  /-- The proportion $S_0$ free of parasites. -/
  S0 : ℝ

namespace State

/-- The proportion $I = I_L + I_0$ of blood-stage infections. -/
def infected (x : State) : ℝ := x.IL + x.I0

/-- The total $I_L + I_0 + S_L + S_0$, which is $1$ for proportions of a population. -/
def total (x : State) : ℝ := x.IL + x.I0 + x.SL + x.S0

/-- The four proportions $I_L, I_0, S_L, S_0$ of the state are nonnegative (the source's Table 1
takes each in $[0, 1]$; with total $1$, nonnegativity gives the upper bounds). -/
def Nonneg (x : State) : Prop := 0 ≤ x.IL ∧ 0 ≤ x.I0 ∧ 0 ≤ x.SL ∧ 0 ≤ x.S0

end State

/-- The force of infection $\lambda I + \delta$, for the transmission rate $\lambda$ and the
importation rate $\delta$. -/
def force (lam δ : ℝ) (x : State) : ℝ := lam * x.infected + δ

/-- The right-hand side of the model's equations, with $\Lambda = \lambda I + \delta$:

$$\begin{aligned}
\dot I_L &= (1 - \alpha)\Lambda (S_0 + S_L) + \Lambda I_0 + (1 - \alpha) f S_L
  - \gamma_L I_L - r I_L,\\
\dot I_0 &= -\Lambda I_0 + \gamma_L I_L - r I_0,\\
\dot S_L &= -(1 - \alpha(1 - \beta))(\Lambda + f) S_L + \alpha(1 - \beta)\Lambda S_0
  - \gamma_L S_L + r I_L,\\
\dot S_0 &= -(1 - \alpha\beta)\Lambda S_0 + \alpha\beta\Lambda S_L + \alpha\beta f S_L
  + \gamma_L S_L + r I_0.
\end{aligned}$$

Source: Champagne et al. (2022), Eqs. (1)–(4). -/
def field (θ : Params) (lam δ : ℝ) (x : State) : State where
  IL := (1 - θ.α) * force lam δ x * (x.S0 + x.SL) + force lam δ x * x.I0
    + (1 - θ.α) * θ.f * x.SL - θ.γL * x.IL - θ.r * x.IL
  I0 := -force lam δ x * x.I0 + θ.γL * x.IL - θ.r * x.I0
  SL := -(1 - θ.α * (1 - θ.β)) * (force lam δ x + θ.f) * x.SL
    + θ.α * (1 - θ.β) * force lam δ x * x.S0 - θ.γL * x.SL + θ.r * x.IL
  S0 := -(1 - θ.α * θ.β) * force lam δ x * x.S0 + force lam δ x * θ.α * θ.β * x.SL
    + θ.α * θ.β * θ.f * x.SL + θ.γL * x.SL + θ.r * x.I0

/-- The model's equations conserve the total population: the four components of `field` sum
to $0$ (derived here; the source's Section 2.1 takes $I_L + I_0 + S_L + S_0 = 1$). -/
theorem total_field (θ : Params) (lam δ : ℝ) (x : State) : (field θ lam δ x).total = 0 := by
  simp only [field, State.total]
  ring

/-- `x` is an equilibrium of the model with transmission rate $\lambda$ and importation rate
$\delta$: all four right-hand sides of Eqs. (1)–(4) (`field`) vanish there. When
$I_L + I_0 + S_L + S_0 = 1$ these are the source's equilibrium equations (7)–(10), which write
$S_0 + S_L = 1 - I$ in Eq. (7). -/
def IsEquilibrium (θ : Params) (lam δ : ℝ) (x : State) : Prop :=
  field θ lam δ x = ⟨0, 0, 0, 0⟩

/-- The observed incidence $h = \rho\,[(\lambda I + \delta)(1 - I) + f S_L]$, the rate of
observed newly arising blood-stage infections, for the observation rate $\rho$.

Source: Champagne et al. (2022), Section 3.1, the definition before Eq. (12). -/
def observedIncidence (θ : Params) (ρ lam δ : ℝ) (x : State) : ℝ :=
  ρ * (force lam δ x * (1 - x.infected) + θ.f * x.SL)

/-- The equilibrium prevalence computed from the observed incidence $h$ and the observation
rate $\rho$: $I^* = h(1 - \alpha)/(\rho r)$. Lean's division gives $I^* = 0$ when $\rho r = 0$.

Source: Champagne et al. (2022), Eq. (12). -/
noncomputable def calibratedPrevalence (θ : Params) (ρ h : ℝ) : ℝ :=
  h * (1 - θ.α) / (ρ * θ.r)

/-- The importation rate computed from the observed incidence $h$, the observation rate $\rho$
and the observed proportion $p$ of imported cases: $\delta = ph/(\rho(1 - I^*))$, with $I^*$
from `calibratedPrevalence`. Lean's division gives $\delta = 0$ when $\rho(1 - I^*) = 0$.

Source: Champagne et al. (2022), Eq. (13). -/
noncomputable def calibratedImportation (θ : Params) (ρ h p : ℝ) : ℝ :=
  p * h / (ρ * (1 - calibratedPrevalence θ ρ h))

/-- `x` is an equilibrium of the model with transmission rate $\lambda$ and importation rate
$\delta$, its proportions sum to $1$, its observed incidence (for the observation rate $\rho$)
is $h$, and $p$ is the observed proportion of imported cases: $ph = \rho\delta(1 - I)$. No sign
condition is imposed on the state or on $\lambda$ and $\delta$.

Source: Champagne et al. (2022), Section 3.1 (Eqs. (7)–(10) and the definitions of $h$ and
$p$). -/
structure IsCalibratedEquilibrium (θ : Params) (ρ h p lam δ : ℝ) (x : State) : Prop where
  isEquilibrium : IsEquilibrium θ lam δ x
  total_eq_one : x.total = 1
  observedIncidence_eq : observedIncidence θ ρ lam δ x = h
  imported_eq : p * h = ρ * δ * (1 - x.infected)

/-- The polynomial $P(\lambda)$ of the source's Theorem 1, for the prevalence $I$ and the
importation rate $\delta$:

$$\begin{aligned}
P(\lambda) ={}& \lambda^3 I^3 (1 - I)
  + \lambda^2 \Bigl[I^2 (1 - I)(3\delta + 2\gamma_L + r + f) - I^3 \frac{r}{1 - \alpha}\Bigr]\\
&+ \lambda \Bigl[I (1 - I)\bigl[(\delta + \gamma_L + f)(\delta + \gamma_L + r)
  + \delta(2\delta + 2\gamma_L + r + f)\bigr]
  - I^2 \frac{r}{1 - \alpha}(2\delta + 2\gamma_L + r + \alpha\beta f)\Bigr]\\
&+ (\delta + \gamma_L + r)\Bigl(\delta(1 - I)(\delta + \gamma_L + f)
  - \frac{r I}{1 - \alpha}\bigl(\delta + \gamma_L + (1 - \alpha(1 - \beta)) f\bigr)\Bigr)
  + f r (\delta + r) I.
\end{aligned}$$

It has degree at most three, and degree three when $I \ne 0$ and $I \ne 1$
(`natDegree_calibrationPoly`). Lean's division gives $r/(1 - \alpha) = 0$ when $\alpha = 1$. By
`IsEquilibrium.eval_calibrationPoly`, when $\alpha \ne 1$, the transmission rate of an equilibrium
whose proportions sum to $1$ is a root of the polynomial built from its prevalence and
importation rate.

Source: Champagne et al. (2022), Eq. (17) and Theorem 1. -/
noncomputable def calibrationPoly (θ : Params) (I δ : ℝ) : ℝ[X] :=
  C (I ^ 3 * (1 - I)) * X ^ 3
    + C (I ^ 2 * (1 - I) * (3 * δ + 2 * θ.γL + θ.r + θ.f) - I ^ 3 * (θ.r / (1 - θ.α))) * X ^ 2
    + C (I * (1 - I) * ((δ + θ.γL + θ.f) * (δ + θ.γL + θ.r)
          + δ * (2 * δ + 2 * θ.γL + θ.r + θ.f))
        - I ^ 2 * (θ.r / (1 - θ.α)) * (2 * δ + 2 * θ.γL + θ.r + θ.α * θ.β * θ.f)) * X
    + C ((δ + θ.γL + θ.r) * (δ * (1 - I) * (δ + θ.γL + θ.f)
          - θ.r * I / (1 - θ.α) * (δ + θ.γL + (1 - θ.α * (1 - θ.β)) * θ.f))
        + θ.f * θ.r * (δ + θ.r) * I)

/-- For $\alpha \ne 1$, $P(\lambda)$ is the right-hand side of the source's Eq. (16): with
$\Lambda = \lambda I + \delta$,

$$P(\lambda) = (\Lambda + \gamma_L + (1 - \alpha(1 - \beta)) f)(\Lambda + \gamma_L + r)
  \Bigl(\Lambda (1 - I) - \frac{r}{1 - \alpha} I\Bigr)
  + f\alpha(1 - \beta)\Lambda(1 - I)(\Lambda + \gamma_L + r) + f r I (\Lambda + r).$$

Source: Champagne et al. (2022), Eqs. (16) and (17). -/
theorem eval_calibrationPoly (θ : Params) (I δ lam : ℝ) (hα : θ.α ≠ 1) :
    (calibrationPoly θ I δ).eval lam =
      (lam * I + δ + θ.γL + (1 - θ.α * (1 - θ.β)) * θ.f) * (lam * I + δ + θ.γL + θ.r)
          * ((lam * I + δ) * (1 - I) - θ.r / (1 - θ.α) * I)
        + θ.f * θ.α * (1 - θ.β) * (lam * I + δ) * (1 - I) * (lam * I + δ + θ.γL + θ.r)
        + θ.f * θ.r * I * (lam * I + δ + θ.r) := by
  have h1 : (1 - θ.α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  simp only [calibrationPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

/-- If $I \ne 0$ and $I \ne 1$, then $P$ has degree $3$.

Source: Champagne et al. (2022), Eq. (17). -/
theorem natDegree_calibrationPoly (θ : Params) {I : ℝ} (δ : ℝ) (hI0 : I ≠ 0) (hI1 : I ≠ 1) :
    (calibrationPoly θ I δ).natDegree = 3 :=
  natDegree_cubic (mul_ne_zero (pow_ne_zero 3 hI0) (sub_ne_zero.mpr (Ne.symm hI1)))

/-- If $I \ne 0$ and $I \ne 1$, then the leading coefficient of $P$ is $I^3 (1 - I)$.

Source: Champagne et al. (2022), Eq. (17). -/
theorem leadingCoeff_calibrationPoly (θ : Params) {I : ℝ} (δ : ℝ) (hI0 : I ≠ 0)
    (hI1 : I ≠ 1) : (calibrationPoly θ I δ).leadingCoeff = I ^ 3 * (1 - I) :=
  leadingCoeff_cubic (mul_ne_zero (pow_ne_zero 3 hI0) (sub_ne_zero.mpr (Ne.symm hI1)))

section Equilibrium

variable {θ : Params} {lam δ : ℝ} {x : State}

private theorem IsEquilibrium.eqs (hx : IsEquilibrium θ lam δ x) :
    (field θ lam δ x).IL = 0 ∧ (field θ lam δ x).I0 = 0 ∧ (field θ lam δ x).SL = 0 := by
  unfold IsEquilibrium at hx
  rw [hx]
  exact ⟨rfl, rfl, rfl⟩

/-- At an equilibrium whose proportions sum to $1$, with $\alpha \ne 1$, the observed incidence
is $h = r \rho I/(1 - \alpha)$.

Source: Champagne et al. (2022), Eq. (11) and the derivation of Eq. (12). -/
theorem IsEquilibrium.observedIncidence_eq (hx : IsEquilibrium θ lam δ x) (h1 : x.total = 1)
    (hα : θ.α ≠ 1) (ρ : ℝ) :
    observedIncidence θ ρ lam δ x = θ.r * ρ * x.infected / (1 - θ.α) := by
  obtain ⟨e7, e8, -⟩ := hx.eqs
  have hα' : (1 - θ.α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  simp only [field, force, State.infected, State.total] at e7 e8 h1
  rw [eq_div_iff hα']
  simp only [observedIncidence, force, State.infected]
  linear_combination ρ * (e7 + e8) - ρ * (1 - θ.α) * (lam * (x.IL + x.I0) + δ) * h1

/-- At an equilibrium whose proportions sum to $1$, with $r \ne 0$, $\rho \ne 0$ and
$\alpha \ne 1$, the prevalence $I = I_L + I_0$ is $h(1 - \alpha)/(\rho r)$, where $h$ is the
observed incidence.

Source: Champagne et al. (2022), Eq. (12). -/
theorem IsEquilibrium.infected_eq_calibratedPrevalence (hx : IsEquilibrium θ lam δ x)
    (h1 : x.total = 1) {ρ : ℝ} (hr : θ.r ≠ 0) (hρ : ρ ≠ 0) (hα : θ.α ≠ 1) :
    x.infected = calibratedPrevalence θ ρ (observedIncidence θ ρ lam δ x) := by
  have hα' : (1 - θ.α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [hx.observedIncidence_eq h1 hα, calibratedPrevalence]
  field_simp

/-- For $\rho \ne 0$ and $I^* \ne 1$, the observed proportion $p$ of imported cases satisfies
$ph = \rho\delta(1 - I^*)$ exactly when $\delta = ph/(\rho(1 - I^*))$, where
$I^* = h(1 - \alpha)/(\rho r)$.

Source: Champagne et al. (2022), Eq. (13), first form. -/
theorem eq_calibratedImportation_iff (θ : Params) {ρ h p δ : ℝ} (hρ : ρ ≠ 0)
    (hI : calibratedPrevalence θ ρ h ≠ 1) :
    p * h = ρ * δ * (1 - calibratedPrevalence θ ρ h) ↔ δ = calibratedImportation θ ρ h p := by
  have hI' : (1 - calibratedPrevalence θ ρ h) ≠ 0 := sub_ne_zero.mpr (Ne.symm hI)
  rw [calibratedImportation, eq_div_iff (mul_ne_zero hρ hI')]
  constructor <;> intro h <;> linear_combination -h

/-- For $\rho r \ne 0$, the importation rate of Eq. (13) is $\delta = phr/(r\rho - h(1 - \alpha))$
(with Lean's division by $0$ on both sides when $r\rho = h(1 - \alpha)$).

Source: Champagne et al. (2022), Eq. (13), second form. -/
theorem calibratedImportation_eq (θ : Params) {ρ : ℝ} (h p : ℝ) (hρ : ρ ≠ 0) (hr : θ.r ≠ 0) :
    calibratedImportation θ ρ h p = p * h * θ.r / (θ.r * ρ - h * (1 - θ.α)) := by
  rw [calibratedImportation, calibratedPrevalence, one_sub_div (mul_ne_zero hρ hr),
    mul_div_assoc', div_div_eq_mul_div, show p * h * (ρ * θ.r) = ρ * (p * h * θ.r) by ring,
    show ρ * (ρ * θ.r - h * (1 - θ.α)) = ρ * (θ.r * ρ - h * (1 - θ.α)) by ring,
    mul_div_mul_left _ _ hρ]

/-- For $h > 0$, $\rho > 0$, $r > 0$ and $\alpha < 1$, the calibrated prevalence
$I^* = h(1 - \alpha)/(\rho r)$ is positive.

Source: Champagne et al. (2022), Eq. (12) for $I^*$; the bound is derived here. -/
theorem calibratedPrevalence_pos (θ : Params) {ρ h : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hr : 0 < θ.r) (hα : θ.α < 1) : 0 < calibratedPrevalence θ ρ h := by
  unfold calibratedPrevalence
  have : 0 < 1 - θ.α := sub_pos.mpr hα
  positivity

/-- For $\rho > 0$, $r > 0$ and $\alpha < 1$, the calibrated prevalence is below $1$ exactly when
$h < \rho r/(1 - \alpha)$.

Source: Champagne et al. (2022), Section 3.2, last paragraph. -/
theorem calibratedPrevalence_lt_one_iff (θ : Params) {ρ h : ℝ} (hρ : 0 < ρ) (hr : 0 < θ.r)
    (hα : θ.α < 1) : calibratedPrevalence θ ρ h < 1 ↔ h < ρ * θ.r / (1 - θ.α) := by
  have h1 : 0 < 1 - θ.α := sub_pos.mpr hα
  rw [calibratedPrevalence, div_lt_one (mul_pos hρ hr), lt_div_iff₀ h1]

/-- At an equilibrium whose proportions sum to $1$, with $\alpha \ne 1$, the transmission rate
$\lambda$ is a root of the polynomial $P$ built from the prevalence $I = I_L + I_0$ and the
importation rate $\delta$: eliminating $I_L$ and $S_L$ from the equilibrium equations gives
$P(\lambda) = 0$.

Source: Champagne et al. (2022), Eqs. (14)–(17). -/
theorem IsEquilibrium.eval_calibrationPoly (hx : IsEquilibrium θ lam δ x) (h1 : x.total = 1)
    (hα : θ.α ≠ 1) : (calibrationPoly θ x.infected δ).eval lam = 0 := by
  obtain ⟨e7, e8, e9⟩ := hx.eqs
  have hα' : (1 - θ.α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [VivaxTransmissionCalibration.eval_calibrationPoly θ _ _ _ hα]
  simp only [field, force, State.infected, State.total] at e7 e8 e9 h1 ⊢
  have hc : θ.r / (1 - θ.α) * (1 - θ.α) = θ.r := div_mul_cancel₀ _ hα'
  generalize θ.r / (1 - θ.α) = c at hc ⊢
  rw [← mul_right_inj' hα', mul_zero]
  set Λ := lam * (x.IL + x.I0) + δ
  set a := θ.α * (1 - θ.β)
  linear_combination (Λ + θ.γL + (1 - a) * θ.f) * (Λ + θ.γL + θ.r) * (e7 + e8)
    - (Λ + θ.γL + (1 - a) * θ.f) * (Λ + θ.γL + θ.r) * (1 - θ.α) * Λ * h1
    - (Λ + θ.γL + (1 - a) * θ.f) * (Λ + θ.γL + θ.r) * (x.IL + x.I0) * hc
    + (1 - θ.α) * θ.f * (Λ + θ.γL + θ.r) * e9
    - (1 - θ.α) * θ.f * (Λ + θ.γL + θ.r) * a * Λ * h1
    - (1 - θ.α) * θ.f * θ.r * e8

end Equilibrium

namespace IsCalibratedEquilibrium

variable {θ : Params} {ρ h p lam δ : ℝ} {x : State}

/-- At a calibrated equilibrium, with $r \ne 0$, $\rho \ne 0$ and $\alpha \ne 1$, the prevalence
$I = I_L + I_0$ is the calibrated prevalence $I^* = h(1 - \alpha)/(\rho r)$.

Source: Champagne et al. (2022), Eq. (12). -/
theorem infected_eq (hc : IsCalibratedEquilibrium θ ρ h p lam δ x) (hr : θ.r ≠ 0) (hρ : ρ ≠ 0)
    (hα : θ.α ≠ 1) : x.infected = calibratedPrevalence θ ρ h := by
  rw [← hc.observedIncidence_eq]
  exact hc.isEquilibrium.infected_eq_calibratedPrevalence hc.total_eq_one hr hρ hα

/-- At a calibrated equilibrium, with $r \ne 0$, $\rho \ne 0$, $\alpha \ne 1$ and $I^* \ne 1$,
the importation rate is $\delta = ph/(\rho(1 - I^*))$.

Source: Champagne et al. (2022), Eq. (13). -/
theorem importation_eq (hc : IsCalibratedEquilibrium θ ρ h p lam δ x) (hr : θ.r ≠ 0)
    (hρ : ρ ≠ 0) (hα : θ.α ≠ 1) (hI : calibratedPrevalence θ ρ h ≠ 1) :
    δ = calibratedImportation θ ρ h p :=
  (eq_calibratedImportation_iff θ hρ hI).mp <| by
    rw [← hc.infected_eq hr hρ hα]
    exact hc.imported_eq

/-- At a calibrated equilibrium, with $r \ne 0$, $\rho \ne 0$, $\alpha \ne 1$ and $I^* \ne 1$,
the transmission rate $\lambda$ is a root of the polynomial $P$ built from the calibrated
prevalence $I^*$ and the calibrated importation rate $\delta$.

Source: Champagne et al. (2022), Section 3.1, Eqs. (12)–(17). -/
theorem eval_calibrationPoly (hc : IsCalibratedEquilibrium θ ρ h p lam δ x) (hr : θ.r ≠ 0)
    (hρ : ρ ≠ 0) (hα : θ.α ≠ 1) (hI : calibratedPrevalence θ ρ h ≠ 1) :
    (calibrationPoly θ (calibratedPrevalence θ ρ h) (calibratedImportation θ ρ h p)).eval lam =
      0 := by
  rw [← hc.importation_eq hr hρ hα hI, ← hc.infected_eq hr hρ hα]
  exact hc.isEquilibrium.eval_calibrationPoly hc.total_eq_one hα

end IsCalibratedEquilibrium

/-! ### Uniqueness of the calibrated transmission rate from the root bounds -/

section Uniqueness

variable {θ : Params} {ρ h p lam lam₁ lam₂ δ δ₁ δ₂ : ℝ} {x x₁ x₂ : State}

private theorem two_le_card_of_ne {s : Multiset ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : 2 ≤ Multiset.card s := by
  have hnd : (a ::ₘ {b} : Multiset ℝ).Nodup := by simp [hab]
  have hle : (a ::ₘ {b} : Multiset ℝ) ≤ s := (Multiset.le_iff_subset hnd).mpr fun x hx => by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa using Multiset.card_le_card hle

/-- The amended hypotheses of Theorem 1, with the added bound $h < \rho r/(1 - \alpha)$, give
$\rho > 0$ and $0 < I^* < 1$. -/
private theorem calibration_bounds {ρ h : ℝ} (hr : 0 < θ.r) (hα : θ.α < 1) (hh : 0 < h)
    (hhρ : h < ρ * θ.r / (1 - θ.α)) :
    0 < ρ ∧ 0 < calibratedPrevalence θ ρ h ∧ calibratedPrevalence θ ρ h < 1 := by
  have h1 : 0 < 1 - θ.α := sub_pos.mpr hα
  have hρr : 0 < ρ * θ.r := (div_pos_iff_of_pos_right h1).mp (hh.trans hhρ)
  have hρ : 0 < ρ := by
    by_contra hc
    nlinarith [not_lt.mp hc]
  exact ⟨hρ, calibratedPrevalence_pos θ hh hρ hr hα,
    (calibratedPrevalence_lt_one_iff θ hρ hr hα).mpr hhρ⟩

private theorem IsCalibratedEquilibrium.mem_roots (hc : IsCalibratedEquilibrium θ ρ h p lam δ x)
    (hr : 0 < θ.r) (hα : θ.α < 1) (hh : 0 < h) (hhρ : h < ρ * θ.r / (1 - θ.α)) :
    lam ∈ (calibrationPoly θ (calibratedPrevalence θ ρ h)
      (calibratedImportation θ ρ h p)).roots := by
  obtain ⟨hρ, hI0, hI1⟩ := calibration_bounds hr hα hh hhρ
  have hP : calibrationPoly θ (calibratedPrevalence θ ρ h) (calibratedImportation θ ρ h p) ≠ 0 :=
    fun h0 => by
      have := leadingCoeff_calibrationPoly θ (calibratedImportation θ ρ h p) hI0.ne' hI1.ne
      rw [h0, leadingCoeff_zero] at this
      have : 0 < calibratedPrevalence θ ρ h ^ 3 * (1 - calibratedPrevalence θ ρ h) :=
        mul_pos (pow_pos hI0 3) (sub_pos.mpr hI1)
      linarith
  exact (Polynomial.mem_roots hP).mpr (hc.eval_calibrationPoly hr.ne' hρ.ne' hα.ne hI1.ne)

/-- **Uniqueness of the positive calibrated transmission rate.** Let $r > 0$, $\alpha < 1$ and
$0 < h < \rho r/(1 - \alpha)$. If the polynomial $P$ built from the calibrated $I^*$ and
$\delta$ (`calibrationPoly`) has at most one positive real root, counting multiplicity (the
first clause of the source's Theorem 1), then two calibrated equilibria
(`IsCalibratedEquilibrium`) with positive transmission rates $\lambda_1$ and $\lambda_2$ have
$\lambda_1 = \lambda_2$. No sign condition is imposed on the states.

Source: Champagne et al. (2022), Section 3.1 and Theorem 1; the implication is derived here. -/
theorem IsCalibratedEquilibrium.lam_eq_of_pos (hr : 0 < θ.r) (hα : θ.α < 1) (hh : 0 < h)
    (hhρ : h < ρ * θ.r / (1 - θ.α))
    (hP : ((calibrationPoly θ (calibratedPrevalence θ ρ h)
      (calibratedImportation θ ρ h p)).roots.filter (0 < ·)).card ≤ 1)
    (h₁ : IsCalibratedEquilibrium θ ρ h p lam₁ δ₁ x₁)
    (h₂ : IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂) (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) :
    lam₁ = lam₂ := by
  by_contra hne
  exact absurd hP (not_le.mpr (two_le_card_of_ne
    (Multiset.mem_filter.mpr ⟨h₁.mem_roots hr hα hh hhρ, hl₁⟩)
    (Multiset.mem_filter.mpr ⟨h₂.mem_roots hr hα hh hhρ, hl₂⟩) hne))

/-- A calibrated equilibrium with transmission rate $0$ and $S_0 \ge 0$ excludes one with a
positive transmission rate, under the hypotheses of `IsCalibratedEquilibrium.lam_eq_of_nonneg`. -/
private theorem IsCalibratedEquilibrium.false_of_zero_of_pos (hr : 0 < θ.r) (hα : θ.α < 1)
    (hf : 0 ≤ θ.f) (hh : 0 < h) (hhρ : h < ρ * θ.r / (1 - θ.α))
    (hP : 2 ≤ ((calibrationPoly θ (calibratedPrevalence θ ρ h)
        (calibratedImportation θ ρ h p)).roots.filter (0 ≤ ·)).card →
      θ.α * θ.β * θ.f = 0 ∧ θ.γL = 0 ∧ calibratedImportation θ ρ h p = 0)
    (h₁ : IsCalibratedEquilibrium θ ρ h p 0 δ₁ x₁)
    (h₂ : IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂) (hl₂ : 0 < lam₂) (hS : 0 ≤ x₁.S0) :
    False := by
  obtain ⟨hρ, hI0, hI1⟩ := calibration_bounds hr hα hh hhρ
  have hα' : (1 - θ.α) ≠ 0 := (sub_pos.mpr hα).ne'
  obtain ⟨hαβf, hγ, hδ⟩ := hP <| two_le_card_of_ne
    (Multiset.mem_filter.mpr ⟨h₁.mem_roots hr hα hh hhρ, le_rfl⟩)
    (Multiset.mem_filter.mpr ⟨h₂.mem_roots hr hα hh hhρ, hl₂.le⟩) hl₂.ne
  have hδ₁ : δ₁ = 0 := (h₁.importation_eq hr.ne' hρ.ne' hα.ne hI1.ne).trans hδ
  have hinf : x₁.infected = calibratedPrevalence θ ρ h := h₁.infected_eq hr.ne' hρ.ne' hα.ne
  have hev := h₂.eval_calibrationPoly hr.ne' hρ.ne' hα.ne hI1.ne
  rw [VivaxTransmissionCalibration.eval_calibrationPoly _ _ _ _ hα.ne, hδ, hγ] at hev
  set I := calibratedPrevalence θ ρ h
  have hf0 : θ.f ≠ 0 := by
    intro hf0
    have h0 := h₁.observedIncidence_eq
    simp only [observedIncidence, force, hδ₁, hf0, zero_mul, add_zero, mul_zero] at h0
    exact hh.ne' h0.symm
  have hαβ : θ.α * θ.β = 0 := (mul_eq_zero.mp hαβf).resolve_right hf0
  obtain ⟨e7, e8, -⟩ := h₁.isEquilibrium.eqs
  have ht := h₁.total_eq_one
  simp only [field, force, State.infected, State.total, hδ₁, hγ] at e7 e8 ht hinf
  have hI0' : x₁.I0 = 0 := by
    have : θ.r * x₁.I0 = 0 := by linear_combination -e8
    exact (mul_eq_zero.mp this).resolve_left hr.ne'
  have hc : θ.r / (1 - θ.α) * (1 - θ.α) = θ.r := div_mul_cancel₀ _ hα'
  generalize θ.r / (1 - θ.α) = c at hc hev
  set Λ := lam₂ * I with hΛ
  have hΛ0 : 0 < Λ := mul_pos hl₂ hI0
  have key : (Λ + θ.r) * Λ * ((Λ + θ.f) * (1 - I) - c * I) = 0 := by
    linear_combination hev + (Λ + θ.r) * θ.f * I * hc + (Λ + θ.r) * θ.f * c * I * hαβ
  have key2 : (Λ + θ.f) * (1 - I) - c * I = 0 :=
    (mul_eq_zero.mp key).resolve_left (mul_pos (by linarith) hΛ0).ne'
  have hfin : (1 - θ.α) * (θ.f * x₁.S0 + Λ * (1 - I)) = 0 := by
    linear_combination (1 - θ.α) * θ.f * ht - (1 - θ.α) * θ.f * hinf - e7 - θ.r * hinf
      + θ.r * hI0' + I * hc + (1 - θ.α) * key2
  have hfin' : θ.f * x₁.S0 + Λ * (1 - I) = 0 := (mul_eq_zero.mp hfin).resolve_left hα'
  nlinarith [mul_nonneg hf hS, mul_pos hΛ0 (sub_pos.mpr hI1)]

/-- **Uniqueness of the nonnegative calibrated transmission rate.** Let $r > 0$, $\alpha < 1$,
$f \ge 0$ and $0 < h < \rho r/(1 - \alpha)$, and let $P$ be the polynomial built from the
calibrated $I^*$ and $\delta$ (`calibrationPoly`). Suppose that $P$ has at most one positive
real root, and that it has at least two nonnegative real roots only if $\alpha\beta f = 0$,
$\gamma_L = 0$ and $\delta = 0$, roots counted with multiplicity (the two clauses of the source's
Theorem 1, as stated in `WantedExt.Biology.Epidemiology.VivaxTransmissionCalibrationWanted`).
Then two calibrated equilibria (`IsCalibratedEquilibrium`) with nonnegative transmission rates
$\lambda_1$ and $\lambda_2$, and with $S_0 \ge 0$ in both states, have $\lambda_1 = \lambda_2$.

Source: Champagne et al. (2022), Section 3.1 and the remark after Theorem 1 (a unique
nonnegative solution except when $\alpha\beta = \gamma_L = \delta = 0$); the implication, which
needs $S_0 \ge 0$ in that case, is derived here. -/
theorem IsCalibratedEquilibrium.lam_eq_of_nonneg (hr : 0 < θ.r) (hα : θ.α < 1) (hf : 0 ≤ θ.f)
    (hh : 0 < h) (hhρ : h < ρ * θ.r / (1 - θ.α))
    (hP₁ : ((calibrationPoly θ (calibratedPrevalence θ ρ h)
      (calibratedImportation θ ρ h p)).roots.filter (0 < ·)).card ≤ 1)
    (hP₂ : 2 ≤ ((calibrationPoly θ (calibratedPrevalence θ ρ h)
        (calibratedImportation θ ρ h p)).roots.filter (0 ≤ ·)).card →
      θ.α * θ.β * θ.f = 0 ∧ θ.γL = 0 ∧ calibratedImportation θ ρ h p = 0)
    (h₁ : IsCalibratedEquilibrium θ ρ h p lam₁ δ₁ x₁)
    (h₂ : IsCalibratedEquilibrium θ ρ h p lam₂ δ₂ x₂) (hl₁ : 0 ≤ lam₁) (hl₂ : 0 ≤ lam₂)
    (hS₁ : 0 ≤ x₁.S0) (hS₂ : 0 ≤ x₂.S0) : lam₁ = lam₂ := by
  rcases hl₁.eq_or_lt with h0₁ | hp₁ <;> rcases hl₂.eq_or_lt with h0₂ | hp₂
  · rw [← h0₁, ← h0₂]
  · rw [← h0₁] at h₁
    exact (h₁.false_of_zero_of_pos hr hα hf hh hhρ hP₂ h₂ hp₂ hS₁).elim
  · rw [← h0₂] at h₂
    exact (h₂.false_of_zero_of_pos hr hα hf hh hhρ hP₂ h₁ hp₁ hS₂).elim
  · exact h₁.lam_eq_of_pos hr hα hh hhρ hP₁ h₂ hp₁ hp₂

end Uniqueness


/-! ### Reproduction numbers -/

/-- The new-infection matrix $F$ of the next-generation method, without importation, on the
compartments $(I_L, I_0, S_L)$ at the disease-free state $S_0 = 1$:

$$F = \begin{pmatrix} \lambda(1 - \alpha) & \lambda(1 - \alpha) & 0\\ 0 & 0 & 0\\
  \lambda\alpha(1 - \beta) & \lambda\alpha(1 - \beta) & 0 \end{pmatrix}.$$

Source: Champagne et al. (2022), Section 2.2. -/
def nextGenF (θ : Params) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam * (1 - θ.α), lam * (1 - θ.α), 0;
    0, 0, 0;
    lam * θ.α * (1 - θ.β), lam * θ.α * (1 - θ.β), 0]

/-- The transition matrix $V$ of the next-generation method on the compartments
$(I_L, I_0, S_L)$ at the disease-free state:

$$V = \begin{pmatrix} \gamma_L + r & 0 & -(1 - \alpha) f\\ -\gamma_L & r & 0\\
  -r & 0 & (1 - \alpha(1 - \beta)) f + \gamma_L \end{pmatrix}.$$

Source: Champagne et al. (2022), Section 2.2. -/
def nextGenV (θ : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![θ.γL + θ.r, 0, -((1 - θ.α) * θ.f);
    -θ.γL, θ.r, 0;
    -θ.r, 0, (1 - θ.α * (1 - θ.β)) * θ.f + θ.γL]

/-- The reproduction number under control $R_c$, without importation: the spectral radius (the
largest modulus of a complex eigenvalue) of the next-generation matrix $F V^{-1}$ (`nextGenF`,
`nextGenV`). Lean's inverse gives $V^{-1} = 0$, hence $R_c = 0$, when $V$ is singular.

Source: Champagne et al. (2022), Section 2.2. -/
noncomputable def reproductionNumberControl (θ : Params) (lam : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (nextGenF θ lam) (nextGenV θ)

/-- The basic reproduction number $R_0$, without importation: the reproduction number under
control $R_c$ in the absence of treatment, $\alpha = 0$.

Source: Champagne et al. (2022), Section 2.2. -/
noncomputable def basicReproductionNumber (θ : Params) (lam : ℝ) : ℝ :=
  reproductionNumberControl { θ with α := 0 } lam

private theorem spectrum_vecMulVec (u v : Fin 3 → ℂ) :
    spectrum ℂ (vecMulVec u v) = {0, v ⬝ᵥ u} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_vecMulVec, IsRoot.def, Fintype.card_fin,
    eval_sub, eval_smul, eval_pow, eval_pow, eval_X, smul_eq_mul, dotProduct_comm,
    show μ ^ 3 - v ⬝ᵥ u * μ ^ (3 - 1) = μ ^ 2 * (μ - v ⬝ᵥ u) by norm_num; ring, mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem spectralRadius_vecMulVec (u v : Fin 3 → ℂ) :
    spectralRadius ℂ (vecMulVec u v) = ‖v ⬝ᵥ u‖₊ := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum_vecMulVec,
    Set.union_singleton, Set.insert_eq_of_mem (Set.mem_insert _ _), iSup_insert, iSup_singleton]
  simp

/-- For $\lambda \ge 0$, $\alpha \le 1$, $\gamma_L, f \ge 0$, $r > 0$ and
$D = \gamma_L(f + \gamma_L + r) + \alpha f(\beta(r + \gamma_L) - \gamma_L) > 0$ (so that $V$ is
invertible), the reproduction number under control is

$$R_c = \frac{\lambda(1 - \alpha)(\gamma_L + r)(f + \gamma_L)}{r\,[\gamma_L(f + \gamma_L + r)
  + \alpha f(\beta(r + \gamma_L) - \gamma_L)]}.$$

Source: Champagne et al. (2022), Eq. (5). -/
theorem reproductionNumberControl_eq (θ : Params) {lam : ℝ} (hlam : 0 ≤ lam) (hα : θ.α ≤ 1)
    (hγ : 0 ≤ θ.γL) (hf : 0 ≤ θ.f) (hr : 0 < θ.r)
    (hD : 0 < θ.γL * (θ.f + θ.γL + θ.r) + θ.α * θ.f * (θ.β * (θ.r + θ.γL) - θ.γL)) :
    reproductionNumberControl θ lam = lam * (1 - θ.α) * (θ.γL + θ.r) * (θ.f + θ.γL) /
      (θ.r * (θ.γL * (θ.f + θ.γL + θ.r) + θ.α * θ.f * (θ.β * (θ.r + θ.γL) - θ.γL))) := by
  set D := θ.γL * (θ.f + θ.γL + θ.r) + θ.α * θ.f * (θ.β * (θ.r + θ.γL) - θ.γL) with hD_def
  set u : Fin 3 → ℝ := ![lam * (1 - θ.α), 0, lam * θ.α * (1 - θ.β)] with hu
  set w : Fin 3 → ℝ := ![1, 1, 0] with hw
  have hF : nextGenF θ lam = vecMulVec u w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nextGenF, vecMulVec_apply, u, w]
  have hdet : (nextGenV θ).det = θ.r * D := by
    rw [det_fin_three]
    simp [nextGenV, D]
    ring
  have hrD : θ.r * D ≠ 0 := (mul_pos hr hD).ne'
  have hunit : IsUnit (nextGenV θ).det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr hrD
  set y : Fin 3 → ℝ := ![lam * θ.r * (1 - θ.α) * (θ.f + θ.γL) / (θ.r * D),
    lam * θ.γL * (1 - θ.α) * (θ.f + θ.γL) / (θ.r * D),
    lam * θ.r * (θ.r * (1 - θ.α) + (θ.γL + θ.r) * (θ.α * (1 - θ.β))) / (θ.r * D)] with hy_def
  have hVy : nextGenV θ *ᵥ y = u := by
    ext i
    fin_cases i <;> simp [nextGenV, mulVec, dotProduct, Fin.sum_univ_three, y, u] <;>
      field_simp <;> simp only [D] <;> ring
  have hy : (nextGenV θ)⁻¹ *ᵥ u = y := by
    rw [← hVy, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  have hs : w ᵥ* (nextGenV θ)⁻¹ ⬝ᵥ u =
      lam * (1 - θ.α) * (θ.γL + θ.r) * (θ.f + θ.γL) / (θ.r * D) := by
    rw [← dotProduct_mulVec, hy]
    simp [w, y, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  have hmap : (vecMulVec u (w ᵥ* (nextGenV θ)⁻¹)).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => (u i : ℂ)) (fun j => ((w ᵥ* (nextGenV θ)⁻¹) j : ℂ)) := by
    ext i j
    simp [vecMulVec_apply]
  have hdot : (fun j => ((w ᵥ* (nextGenV θ)⁻¹) j : ℂ)) ⬝ᵥ (fun i => (u i : ℂ)) =
      ((w ᵥ* (nextGenV θ)⁻¹ ⬝ᵥ u : ℝ) : ℂ) := by
    simp [dotProduct]
  have hnn : 0 ≤ lam * (1 - θ.α) * (θ.γL + θ.r) * (θ.f + θ.γL) / (θ.r * D) := by
    have : 0 ≤ 1 - θ.α := sub_nonneg.mpr hα
    have : 0 < θ.r * D := mul_pos hr hD
    positivity
  rw [reproductionNumberControl, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0, hF,
    vecMulVec_mul, hmap, spectralRadius_vecMulVec, hdot, hs, ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- For $\lambda \ge 0$, $\gamma_L > 0$, $f \ge 0$ and $r > 0$, the basic reproduction number
is

$$R_0 = \frac{\lambda(\gamma_L + f)(\gamma_L + r)}{r\gamma_L(f + \gamma_L + r)}.$$

Source: Champagne et al. (2022), Eq. (6), first form. -/
theorem basicReproductionNumber_eq (θ : Params) {lam : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < θ.γL)
    (hf : 0 ≤ θ.f) (hr : 0 < θ.r) :
    basicReproductionNumber θ lam =
      lam * (θ.γL + θ.f) * (θ.γL + θ.r) / (θ.r * θ.γL * (θ.f + θ.γL + θ.r)) := by
  rw [basicReproductionNumber, reproductionNumberControl_eq { θ with α := 0 } hlam zero_le_one
    hγ.le hf hr (by simp only [zero_mul, add_zero]; positivity)]
  simp only [sub_zero, mul_one, zero_mul, add_zero]
  ring

/-- For $\lambda \ge 0$, $\gamma_L > 0$, $f \ge 0$ and $r > 0$, the basic reproduction number
is $R_0 = \lambda/r + \lambda f/(\gamma_L(f + \gamma_L + r))$.

Source: Champagne et al. (2022), Eq. (6), second form. -/
theorem basicReproductionNumber_eq_add (θ : Params) {lam : ℝ} (hlam : 0 ≤ lam)
    (hγ : 0 < θ.γL) (hf : 0 ≤ θ.f) (hr : 0 < θ.r) :
    basicReproductionNumber θ lam = lam / θ.r + lam * θ.f / (θ.γL * (θ.f + θ.γL + θ.r)) := by
  rw [basicReproductionNumber_eq θ hlam hγ hf hr]
  have : 0 < θ.f + θ.γL + θ.r := by positivity
  field_simp
  ring

end Domains.Biology.Epidemiology.VivaxTransmissionCalibration
