/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The demographic Stratonovich SIS model in scaled odds

The infected count has natural and recovery removal, and the contact rate has
multiplicative Stratonovich noise. The scaled odds transform reduces it to a
one-dimensional diffusion with linear noise and logistic drift.

The epidemiological readings below are for the model regime: `N > 0`, `μ + γ > 0`, `σ ≠ 0`, an
initial infected count strictly between `0` and `N` (so `x₀ > 0` in the scaled odds) and times
`t ≥ 0`. Outside it the definitions are totalized formulas; at `μ + γ = 0`, for instance, `C̄ = 0`
and the inverse odds collapse.

Source: O. M. Otunuga, *Time-dependent probability distribution for number of infection
in a stochastic SIS model*, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.4)–(2.10),
(3.5)–(3.6), and Theorems 2–3.
-/

@[expose] public section

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.StratonovichSIS

/-- Parameters: population size, transmission rate, natural death rate, recovery rate,
and transmission noise amplitude. In the source model recruitment balances death.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.1)–(2.4). -/
structure Params where
  population : ℝ
  beta : ℝ
  mu : ℝ
  gamma : ℝ
  sigma : ℝ

/-- The total per-capita removal rate from the infected compartment, `μ+γ`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.2) and (2.4). -/
noncomputable def removal (p : Params) : ℝ := p.mu + p.gamma

/-- The deterministic reproduction number `β/(μ+γ)` of the demographic SIS model.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.7). -/
noncomputable def reproductionNumber (p : Params) : ℝ := p.beta / removal p

/-- The existing deterministic SIS next-generation number gives `β/(μ+γ)` for
nonnegative transmission and positive removal.

Derived here by using the total removal in the existing SIS threshold formula.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.7). -/
theorem reproductionNumber_eq_ngm (p : Params) (hb : 0 ≤ p.beta) (hr : 0 < removal p) :
    reproductionNumber p =
      MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 !![p.beta] !![removal p] :=
  (MathlibExt.Biology.Epidemiology.SIS.R0_eq hb hr).symm

/-- The infected count's deterministic drift in the Stratonovich equation.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.4). -/
noncomputable def infectedDrift (p : Params) (I : ℝ) : ℝ :=
  p.beta / p.population * (p.population - I) * I - removal p * I

/-- The infected count's diffusion amplitude in the Stratonovich and Itô equations.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.4) and (2.6). -/
noncomputable def infectedAmplitude (p : Params) (I : ℝ) : ℝ :=
  p.sigma / p.population * (p.population - I) * I

/-- The infected-count Itô drift, including the Stratonovich-to-Itô correction.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.6). -/
noncomputable def infectedItoDrift (p : Params) (I : ℝ) : ℝ :=
  infectedDrift p I + p.sigma ^ 2 / (2 * p.population ^ 2) *
    (p.population - I) * (p.population - 2 * I) * I

/-- The density exponent `Ā` in the scaled-odds coordinate.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.10). -/
noncomputable def abar (p : Params) : ℝ :=
  2 / p.sigma ^ 2 * (p.beta - removal p - p.sigma ^ 2 / 2)

/-- The scaling `C̄` of the infected count odds.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (2.10). -/
noncomputable def cbar (p : Params) : ℝ := 2 / p.sigma ^ 2 * removal p

/-- For nonzero noise amplitude, the gamma shape parameter `Ā+1` is
`2(β−μ−γ)/σ²`.

Derived here by simplifying (2.10).

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.10) and (3.11). -/
theorem abar_add_one (p : Params) (hs : p.sigma ≠ 0) :
    abar p + 1 = 2 * (p.beta - removal p) / p.sigma ^ 2 := by
  unfold abar
  field_simp
  ring

/-- At positive removal and nonzero noise amplitude, the gamma shape is positive
if and only if the deterministic reproduction number exceeds one.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (3.11) and Remark 3. -/
theorem shape_pos_iff_R0 (p : Params) (hs : p.sigma ≠ 0) (hr : 0 < removal p) :
    0 < abar p + 1 ↔ 1 < reproductionNumber p := by
  rw [abar_add_one p hs, reproductionNumber, lt_div_iff₀ hr,
    div_pos_iff_of_pos_right (sq_pos_of_ne_zero hs)]
  constructor <;> intro h <;> linarith

/-- The scaled odds `x=C̄ I/(N-I)` of the infected count, for `0<I<N`, `μ+γ>0` and `σ≠0`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equation (3.5). -/
noncomputable def scaledOdds (p : Params) (I : ℝ) : ℝ := cbar p * I / (p.population - I)

/-- The infected count corresponding to the scaled odds `x>0`, `Nx/(C̄+x)`, for `N>0`, `μ+γ>0`
and `σ≠0`.

Derived here by inverting the scaled-odds substitution.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.8) and (3.5). -/
noncomputable def fromScaledOdds (p : Params) (x : ℝ) : ℝ := p.population * x / (cbar p + x)

/-- The Jacobian of `I ↦ C̄ I/(N-I)` on the infected interval.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (3.30)–(3.32). -/
noncomputable def oddsJacobian (p : Params) (I : ℝ) : ℝ :=
  p.population * cbar p / (p.population - I) ^ 2

private theorem cbar_pos (p : Params) (hs : p.sigma ≠ 0) (hr : 0 < removal p) : 0 < cbar p :=
  mul_pos (div_pos (by norm_num) (sq_pos_of_ne_zero hs)) hr

/-- The positive scaled odds of an interior infected count transform back to that count.

Derived here by clearing the positive denominator of the inverse substitution.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.8) and (3.5). -/
theorem fromScaledOdds_scaledOdds (p : Params) {I : ℝ} (hI : I ∈ Ioo 0 p.population)
    (hs : p.sigma ≠ 0) (hr : 0 < removal p) :
    0 < scaledOdds p I ∧ fromScaledOdds p (scaledOdds p I) = I := by
  have hC := cbar_pos p hs hr
  have hden := sub_pos.2 hI.2
  have hN : 0 < p.population := hI.1.trans hI.2
  have hx : 0 < scaledOdds p I := div_pos (mul_pos hC hI.1) hden
  refine ⟨hx, ?_⟩
  have hsum : 0 < cbar p + scaledOdds p I := add_pos hC hx
  unfold fromScaledOdds
  apply (div_eq_iff hsum.ne').2
  unfold scaledOdds
  field_simp
  ring

/-- For positive population, positive removal, and nonzero noise amplitude, positive
scaled odds give an infected count strictly between zero and the population size.

Derived here from the inverse transformation.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.5) and (3.5). -/
theorem fromScaledOdds_mem_Ioo (p : Params) (hN : 0 < p.population) (hs : p.sigma ≠ 0)
    (hr : 0 < removal p) {x : ℝ} (hx : 0 < x) :
    fromScaledOdds p x ∈ Ioo 0 p.population := by
  have hc := cbar_pos p hs hr
  have hsum := add_pos hc hx
  refine ⟨div_pos (mul_pos hN hx) hsum, ?_⟩
  apply (div_lt_iff₀ hsum).2
  nlinarith [mul_pos hN hc]

/-- The derivative of the scaled-odds change of variable at `I<N`.

Derived here by the quotient rule.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (3.5) and (3.30)–(3.32). -/
theorem hasDerivAt_scaledOdds (p : Params) {I : ℝ} (hI : I < p.population) :
    HasDerivAt (scaledOdds p) (oddsJacobian p I) I := by
  have hden := (sub_pos.2 hI).ne'
  have h := ((hasDerivAt_id I).const_mul (cbar p)).div
    ((hasDerivAt_const I p.population).sub (hasDerivAt_id I)) hden
  convert h using 1
  · rfl
  · simp only [oddsJacobian, Pi.sub_apply, id_eq]
    congr 1
    ring

/-- Pushing the Stratonovich coefficients forward by the scaled-odds Jacobian yields
logistic drift `(β−μ−γ)x−σ²x²/2` and linear noise amplitude `σx`.

Derived here by multiplying the original coefficients by the derivative in (3.5).

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.4), (2.10), and (3.5)–(3.6). -/
theorem scaledOdds_stratonovich_coefficients (p : Params) {I : ℝ}
    (hI : I ∈ Ioo 0 p.population) (hs : p.sigma ≠ 0) :
    let x := scaledOdds p I
    oddsJacobian p I * infectedDrift p I =
      (p.beta - removal p) * x - p.sigma ^ 2 / 2 * x ^ 2 ∧
    oddsJacobian p I * infectedAmplitude p I = p.sigma * x := by
  have hN := (hI.1.trans hI.2).ne'
  have hden := (sub_pos.2 hI.2).ne'
  dsimp [scaledOdds, oddsJacobian, infectedDrift, infectedAmplitude, cbar]
  constructor
  · field_simp
    ring
  · field_simp

/-- Adding the correction `σ²x/2` to the transformed Stratonovich drift gives
`(σ²/2)x(Ā+2−x)`, the transformed Itô drift.

Derived here by simplifying `Ā`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.10) and (3.6). -/
theorem scaledOdds_ito_drift (p : Params) (hs : p.sigma ≠ 0) (x : ℝ) :
    (p.beta - removal p) * x - p.sigma ^ 2 / 2 * x ^ 2 + p.sigma ^ 2 / 2 * x =
      p.sigma ^ 2 / 2 * x * (abar p + 2 - x) := by
  unfold abar
  field_simp
  ring

/-- The inverse of the factor `Φ(t,0)` in the explicit solution, for driving path `w`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.8)–(2.10). -/
noncomputable def pathGrowth (p : Params) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((p.beta - removal p) * t + p.sigma * (w t - w 0))

/-- The explicit transformed solution, started at `x₀` in the scaled-odds coordinate.
For `x₀ > 0`, `t ≥ 0` and `σ ≠ 0`, when `w` is a Brownian path this is the path formula from (2.8)
in that coordinate.

Derived here by applying (3.5) to (2.8), using initial time zero.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.8)–(2.10), (3.5). -/
noncomputable def transformedPath (p : Params) (x₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  pathGrowth p w t / (x₀⁻¹ + p.sigma ^ 2 / 2 * (∫ u in (0 : ℝ)..t, pathGrowth p w u))

/-- Positive initial scaled odds stay positive in the explicit path formula on `[0,∞)`;
the value at zero is the initial condition.

Derived here from the positive exponential and the nonnegative time integral.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (2.8)–(2.10). -/
theorem transformedPath_pos_and_initial (p : Params) {x₀ : ℝ} (hx : 0 < x₀)
    (w : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < transformedPath p x₀ w t ∧ transformedPath p x₀ w 0 = x₀ := by
  have hi : 0 ≤ ∫ u in (0 : ℝ)..t, pathGrowth p w u :=
    intervalIntegral.integral_nonneg ht (fun u _ => (Real.exp_pos _).le)
  refine ⟨div_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (inv_pos.2 hx) ?_), ?_⟩
  · exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hi
  · simp [transformedPath, pathGrowth]

/-- A formal expression on `0<I<N`, for `N>0`, `μ+γ>0` and `σ≠0`. It is the stationary
infected-count density when `α = Ā+1 > 0`. For `α ≤ 0` it need not be a density: at `N = β = σ = 1`
and `μ+γ = 1` one has `α = 0`, and Lean's `Γ(0) = 0` makes the expression identically zero.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 3, equation (3.30). -/
noncomputable def infectedStationaryDensity (p : Params) (I : ℝ) : ℝ :=
  p.population * (cbar p) ^ (abar p + 1) / Real.Gamma (abar p + 1) *
    I ^ abar p / (p.population - I) ^ (abar p + 2) * Real.exp (-scaledOdds p I)

/-- At an interior infected count, the closed expression equals the unit-rate gamma
PDF formula in scaled odds multiplied by the positive Jacobian. Both are densities when the shape
`Ā+1` is positive; the identity holds for every shape.

Derived here by factoring the positive real powers through the substitution.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorems 2–3, (3.30)–(3.32). -/
theorem infectedStationaryDensity_eq_gammaPDF (p : Params) {I : ℝ}
    (hI : I ∈ Ioo 0 p.population) (hs : p.sigma ≠ 0) (hr : 0 < removal p) :
    infectedStationaryDensity p I = oddsJacobian p I *
      ProbabilityTheory.gammaPDFReal (abar p + 1) 1 (scaledOdds p I) := by
  have hc := cbar_pos p hs hr
  have hd := sub_pos.2 hI.2
  have hx := (fromScaledOdds_scaledOdds p hI hs hr).1
  have ha : abar p + 1 - 1 = abar p := by ring
  have hc' : cbar p ^ (abar p + 1) = cbar p ^ abar p * cbar p := by
    rw [Real.rpow_add hc, Real.rpow_one]
  have hd' : (p.population - I) ^ (abar p + 2) = (p.population - I) ^ abar p *
      (p.population - I) ^ (2 : ℕ) := by
    rw [Real.rpow_add hd, Real.rpow_two]
  rw [infectedStationaryDensity, oddsJacobian, ProbabilityTheory.gammaPDFReal, ite_eq_left hx.le,
    ha, Real.one_rpow, hc', hd']
  unfold scaledOdds
  rw [Real.div_rpow (mul_nonneg hc.le hI.1.le) hd.le, Real.mul_rpow hc.le hI.1.le]
  simp only [one_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- On positive scaled odds the inverse-odds substitution is also a right inverse of
`I ↦ C̄ I/(N-I)`, for positive population and removal and nonzero noise amplitude.

Derived here by clearing the positive denominators.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.8) and (3.5). -/
theorem scaledOdds_fromScaledOdds (p : Params) (hN : 0 < p.population) (hs : p.sigma ≠ 0)
    (hr : 0 < removal p) {x : ℝ} (hx : 0 < x) : scaledOdds p (fromScaledOdds p x) = x := by
  have hc := cbar_pos p hs hr
  have hsum := add_pos hc hx
  have hcomp : p.population - p.population * x / (cbar p + x) =
      p.population * cbar p / (cbar p + x) := by
    field_simp
    ring
  unfold scaledOdds fromScaledOdds
  rw [hcomp]
  have hd : 0 < p.population * cbar p / (cbar p + x) := div_pos (mul_pos hN hc) hsum
  apply (div_eq_iff hd.ne').2
  ring

/-- For an interior initial infected count, `μ+γ>0` and `σ≠0`, the explicit formula stays in `(0,N)`
for nonnegative times and starts at the given count.

Derived here by composing positivity of the transformed path with the inverse odds.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, (2.5) and (2.8)–(2.10). -/
theorem infected_explicit_path_mem_Ioo_and_initial (p : Params) {I₀ : ℝ}
    (hI : I₀ ∈ Ioo 0 p.population) (hs : p.sigma ≠ 0) (hr : 0 < removal p)
    (w : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    fromScaledOdds p (transformedPath p (scaledOdds p I₀) w t) ∈ Ioo 0 p.population ∧
    fromScaledOdds p (transformedPath p (scaledOdds p I₀) w 0) = I₀ := by
  have h := fromScaledOdds_scaledOdds p hI hs hr
  have hpath := transformedPath_pos_and_initial p h.1 w ht
  refine ⟨fromScaledOdds_mem_Ioo p (hI.1.trans hI.2) hs hr hpath.1, ?_⟩
  rw [hpath.2, h.2]

/-- Pointwise convergence of a function of time to the gamma PDF formula at the scaled odds implies
convergence of its Jacobian multiple to `infectedStationaryDensity` at each interior point. For
shape `Ā+1 > 0` these limits are the stationary densities in the two coordinates.

Derived here by multiplying the transformed limit by the time-independent Jacobian.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (3.30) and (3.34). -/
theorem infectedDensity_tendsto_of_transformed (p : Params) {I : ℝ} (hI : I ∈ Ioo 0 p.population)
    (hs : p.sigma ≠ 0) (hr : 0 < removal p) {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop
      (𝓝 (gammaPDFReal (abar p + 1) 1 (scaledOdds p I)))) :
    Filter.Tendsto (fun t => oddsJacobian p I * f t) Filter.atTop
      (𝓝 (infectedStationaryDensity p I)) := by
  rw [infectedStationaryDensity_eq_gammaPDF p hI hs hr]
  exact tendsto_const_nhds.mul hf

end Domains.Biology.Epidemiology.StratonovichSIS
