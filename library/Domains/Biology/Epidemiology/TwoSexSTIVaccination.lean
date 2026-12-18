/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Control reproduction number of the two-sex STI vaccination model

Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar (2023) model a sexually transmitted
infection in a heterosexual population of constant size. Females (`k = f`) and males (`k = m`)
are unvaccinated susceptible `S_k`, vaccinated susceptible `V_k` or infectious `I_k`, with
`S_k + V_k + I_k = N_k^*`. With recruitment equal to the exit rate `d_k`, vaccination rate `u_k`,
vaccine effectiveness `ε_k`, waning rate `θ_k`, recovery rate `α_k` without immunity, and the
forces of infection `λ_{m→f} = β_{m→f} I_m / N_m^*` and `λ_{f→m} = β_{f→m} I_f / N_f^*`, their
system (1)–(2) reads, for `(k, j) ∈ {(f, m), (m, f)}`,

  `Ṡ_k = d_k N_k^* - (λ_{j→k} + u_k + d_k) S_k + α_k I_k + θ_k V_k`,
  `V̇_k = u_k S_k - (1 - ε_k) λ_{j→k} V_k - (d_k + θ_k) V_k`,
  `İ_k = λ_{j→k} (S_k + (1 - ε_k) V_k) - (α_k + d_k) I_k`.

A state is `x : Idx → ℝ` on `Idx = Fin 2 ⊕ (Fin 2 ⊕ Fin 2)`, infected classes first:
`(I_f, I_m)` on `.inl`, `(S_f, V_f)` on `.inr (.inl _)` and `(S_m, V_m)` on `.inr (.inr _)`.
All definitions are total and follow Lean's convention `x / 0 = 0`; each theorem states the
hypotheses it uses, mostly through `Params.Valid`.

## Main definitions

* `Params`, `Params.Valid`, `field`, `feasibleRegion`: the parameters, admissibility, the vector
  field of system (1)–(2) and the feasible region `Ω`.
* `susceptibleFraction`, `vaccinatedFraction`, `effectiveFraction`, `dfe`: the fractions
  `s_k⁰ = (d_k + θ_k) / (u_k + d_k + θ_k)` and `v_k⁰ = u_k / (u_k + d_k + θ_k)` of Eq. (3), the
  effective susceptible fraction `s_k⁰ + (1 - ε_k) v_k⁰` and the disease-free equilibrium `E₀`.
* `controlReproductionNumber`, `basicReproductionNumber`: `R_c(u_f, u_m)` of Eq. (5) and
  `R₀ = R_c(0, 0)` of Eq. (6).
* `newInfectionMatrix`, `transitionMatrix`, `nextGenerationMatrix`: `F`, `V` and `K = F V⁻¹`.
* `couplingBlock`, `uninfectedBlock`, `jacobian`: the Jacobian `[[F - V, 0], [C, D]]` at `E₀`.

## Main results

* `field_dfe`, `eq_dfe_of_field_eq_zero`: `E₀` is an equilibrium, and the only one with
  `I_f = I_m = 0`.
* `nextGenerationMatrix_eq` (Eq. (4)): `K` is anti-diagonal with entries
  `β_{m→f} (S_f⁰ + (1 - ε_f) V_f⁰) / ((α_m + d_m) N_m^*)` and
  `β_{f→m} (S_m⁰ + (1 - ε_m) V_m⁰) / ((α_f + d_f) N_f^*)`.
* `R0_eq_controlReproductionNumber` (Eq. (5)): `ρ(F V⁻¹) = R_c(u_f, u_m)`.
* `basicReproductionNumber_eq` (Eq. (6)): `R₀ = √(β_{f→m} / (α_f + d_f) · β_{m→f} / (α_m + d_m))`.
* `controlReproductionNumber_lt_basicReproductionNumber`: `R_c(u_f, u_m) < R₀` for
  `u_f, u_m > 0`, `ε_f, ε_m > 0` and positive transmission rates.
* `sq_controlReproductionNumber_females`, `sq_controlReproductionNumber_males`,
  `controlReproductionNumber_lt_one_of_females`, `controlReproductionNumber_lt_one_of_males`:
  vaccinating one sex multiplies `R₀²` by `1 - ε_k v_k⁰`, so a one-sex vaccinated fraction
  `v_k⁰ > (1 - R₀⁻²) / ε_k` gives `R_c < 1`.
* `hasFDerivAt_field_dfe`, `isHurwitz_sub_iff_and_exists_re_pos_iff`, `uninfectedBlock_isHurwitz`:
  the linearization at `E₀` and its spectral threshold.
* `dfe_locallyExponentiallyStable`, `dfe_locallyAsymptoticallyStable`, `dfe_unstable`,
  `dfe_threshold` (Theorem 1): for `R_c < 1` the disease-free equilibrium is locally
  exponentially, hence asymptotically, stable, with forward solutions from all nearby states;
  for `R_c > 1` it is unstable.

The spectral radius of the anti-diagonal `K` is computed with
`Matrix.spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq`, and the threshold for `F - V` comes from
`NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one`. The instability proof uses the quadratic form
`b₀ γ_m I_f² + 2 a₀ b₀ I_f I_m + a₀ γ_f I_m²`, with `a₀ = K₀₁ γ_m`, `b₀ = K₁₀ γ_f` and
`γ_k = α_k + d_k`, which grows along solutions near `E₀` when `a₀ b₀ > γ_f γ_m`.

## References

* F. Saldaña, V. Steindorf, A. K. Srivastav, N. Stollenwerk and M. Aguiar, *Optimal vaccine
  allocation for the control of sexually transmitted infections*, J. Math. Biol. 86 (2023), 75,
  doi:10.1007/s00285-023-01910-y, Section 2: system (1)–(2), Eqs. (3)–(6) and Theorem 1.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002),
  29–48, Theorem 2.

-/

@[expose] public section

open Matrix Filter Topology

namespace Domains.Biology.Epidemiology.TwoSexSTIVaccination

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-! ### The model -/

/-- **Parameters of the two-sex STI vaccination model.** For females (`f`) and males (`m`): the
recruitment and exit rate `d_k`, the vaccine effectiveness `ε_k`, the waning rate `θ_k` of
vaccine protection, the recovery rate `α_k`, the constant population size `N_k^*`, and the
female-to-male and male-to-female transmission rates `β_{f→m}`, `β_{m→f}`. The vaccination rates
`u_f`, `u_m` are the controls and are passed separately.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.1 and system (1). -/
structure Params where
  /-- The recruitment and exit rate `d_f` of females. -/
  df : ℝ
  /-- The recruitment and exit rate `d_m` of males. -/
  dm : ℝ
  /-- The vaccine effectiveness `ε_f` for females. -/
  εf : ℝ
  /-- The vaccine effectiveness `ε_m` for males. -/
  εm : ℝ
  /-- The waning rate `θ_f` of vaccine protection in females. -/
  θf : ℝ
  /-- The waning rate `θ_m` of vaccine protection in males. -/
  θm : ℝ
  /-- The recovery rate `α_f` of females. -/
  αf : ℝ
  /-- The recovery rate `α_m` of males. -/
  αm : ℝ
  /-- The female-to-male transmission rate `β_{f→m}`. -/
  βfm : ℝ
  /-- The male-to-female transmission rate `β_{m→f}`. -/
  βmf : ℝ
  /-- The constant number `N_f^*` of sexually active females. -/
  Nf : ℝ
  /-- The constant number `N_m^*` of sexually active males. -/
  Nm : ℝ

/-- **Admissible parameters of the two-sex STI vaccination model.**
Positive exit rates and population sizes, vaccine effectiveness in
`[0, 1]`, and nonnegative waning, recovery and transmission rates.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.1 (nonnegative parameters, `ε_k ∈ [0, 1]`). -/
structure Params.Valid (p : Params) : Prop where
  df_pos : 0 < p.df
  dm_pos : 0 < p.dm
  εf_nonneg : 0 ≤ p.εf
  εf_le_one : p.εf ≤ 1
  εm_nonneg : 0 ≤ p.εm
  εm_le_one : p.εm ≤ 1
  θf_nonneg : 0 ≤ p.θf
  θm_nonneg : 0 ≤ p.θm
  αf_nonneg : 0 ≤ p.αf
  αm_nonneg : 0 ≤ p.αm
  βfm_nonneg : 0 ≤ p.βfm
  βmf_nonneg : 0 ≤ p.βmf
  Nf_pos : 0 < p.Nf
  Nm_pos : 0 < p.Nm

/-- **State indices.** A state is `x : Idx → ℝ` with infected classes first:
`x (.inl 0) = I_f`, `x (.inl 1) = I_m`, and `x (.inr (.inl 0)) = S_f`, `x (.inr (.inl 1)) = V_f`,
`x (.inr (.inr 0)) = S_m`, `x (.inr (.inr 1)) = V_m`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.1. -/
abbrev Idx : Type := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

/-- **Force of infection on females**, `λ_{m→f} = β_{m→f} I_m / N_m^*`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (2) with `N_m = N_m^*`. -/
noncomputable def forceOnFemales (p : Params) (x : Idx → ℝ) : ℝ := p.βmf * x (.inl 1) / p.Nm

/-- **Force of infection on males**, `λ_{f→m} = β_{f→m} I_f / N_f^*`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (2) with `N_f = N_f^*`. -/
noncomputable def forceOnMales (p : Params) (x : Idx → ℝ) : ℝ := p.βfm * x (.inl 0) / p.Nf

/-- **Infected rate** of one sex, `İ_k = λ (S_k + (1 - ε_k) V_k) - (α_k + d_k) I_k`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), third equation. -/
def infectedRate (lam ε α d S V I : ℝ) : ℝ := lam * (S + (1 - ε) * V) - (α + d) * I

/-- **Susceptible rate** of one sex,
`Ṡ_k = d_k N_k^* - (λ + u_k + d_k) S_k + α_k I_k + θ_k V_k`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), first equation with `b_k = d_k`. -/
def susceptibleRate (lam u d N α θ S V I : ℝ) : ℝ := d * N - (lam + u + d) * S + α * I + θ * V

/-- **Vaccinated rate** of one sex, `V̇_k = u_k S_k - (1 - ε_k) λ V_k - (d_k + θ_k) V_k`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), second equation. -/
def vaccinatedRate (lam u ε d θ S V : ℝ) : ℝ := u * S - (1 - ε) * lam * V - (d + θ) * V

/-- **Vector field of the two-sex STI vaccination model** with vaccination rates `u_f`, `u_m`:
the infected rates of females and males on the indices `.inl 0`, `.inl 1`, and the susceptible
and vaccinated rates on `.inr`, each sex `k` exposed to the force of infection from the other.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1)–(2) with constant population sizes (`b_k = d_k`). -/
noncomputable def field (p : Params) (uf um : ℝ) (x : Idx → ℝ) : Idx → ℝ :=
  Sum.elim
    ![infectedRate (forceOnFemales p x) p.εf p.αf p.df (x (.inr (.inl 0))) (x (.inr (.inl 1)))
        (x (.inl 0)),
      infectedRate (forceOnMales p x) p.εm p.αm p.dm (x (.inr (.inr 0))) (x (.inr (.inr 1)))
        (x (.inl 1))]
    (Sum.elim
      ![susceptibleRate (forceOnFemales p x) uf p.df p.Nf p.αf p.θf (x (.inr (.inl 0)))
          (x (.inr (.inl 1))) (x (.inl 0)),
        vaccinatedRate (forceOnFemales p x) uf p.εf p.df p.θf (x (.inr (.inl 0)))
          (x (.inr (.inl 1)))]
      ![susceptibleRate (forceOnMales p x) um p.dm p.Nm p.αm p.θm (x (.inr (.inr 0)))
          (x (.inr (.inr 1))) (x (.inl 1)),
        vaccinatedRate (forceOnMales p x) um p.εm p.dm p.θm (x (.inr (.inr 0)))
          (x (.inr (.inr 1)))])

/-- **Biologically feasible region**: nonnegative states with `S_k + V_k + I_k = N_k^*` for both
sexes.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (the region `Ω`). -/
def feasibleRegion (p : Params) : Set (Idx → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x (.inr (.inl 0)) + x (.inr (.inl 1)) + x (.inl 0) = p.Nf ∧
    x (.inr (.inr 0)) + x (.inr (.inr 1)) + x (.inl 1) = p.Nm}

/-! ### The disease-free equilibrium -/

/-- **Susceptible fraction at the disease-free equilibrium**, `s⁰ = (d + θ) / (u + d + θ)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (3). -/
noncomputable def susceptibleFraction (d θ u : ℝ) : ℝ := (d + θ) / (u + d + θ)

/-- **Vaccinated fraction at the disease-free equilibrium**, `v⁰ = u / (u + d + θ)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (3). -/
noncomputable def vaccinatedFraction (d θ u : ℝ) : ℝ := u / (u + d + θ)

/-- **Effective susceptible fraction**, `s⁰ + (1 - ε) v⁰`: the disease-free population weighted
by susceptibility.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5). -/
noncomputable def effectiveFraction (d θ ε u : ℝ) : ℝ :=
  susceptibleFraction d θ u + (1 - ε) * vaccinatedFraction d θ u

/-- **Disease-free equilibrium** `E₀`: no infection, `S_k⁰ = s_k⁰ N_k^*`, `V_k⁰ = v_k⁰ N_k^*`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (the disease-free equilibrium `E₀`). -/
noncomputable def dfe (p : Params) (uf um : ℝ) : Idx → ℝ :=
  Sum.elim ![0, 0]
    (Sum.elim ![susceptibleFraction p.df p.θf uf * p.Nf, vaccinatedFraction p.df p.θf uf * p.Nf]
      ![susceptibleFraction p.dm p.θm um * p.Nm, vaccinatedFraction p.dm p.θm um * p.Nm])

/-! ### Reproduction numbers -/

/-- **Control reproduction number** `R_c(u_f, u_m)`: the square root of the product of
`β_{f→m} (s_m⁰ + (1 - ε_m) v_m⁰) / (α_f + d_f)` and `β_{m→f} (s_f⁰ + (1 - ε_f) v_f⁰) / (α_m + d_m)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5). -/
noncomputable def controlReproductionNumber (p : Params) (uf um : ℝ) : ℝ :=
  Real.sqrt (p.βfm * effectiveFraction p.dm p.θm p.εm um / (p.αf + p.df) *
    (p.βmf * effectiveFraction p.df p.θf p.εf uf / (p.αm + p.dm)))

/-- **Basic reproduction number** `R₀ = R_c(0, 0)`, without vaccination.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (6). -/
noncomputable def basicReproductionNumber (p : Params) : ℝ := controlReproductionNumber p 0 0

/-- **New-infection matrix** `F` at the disease-free equilibrium, on the infected classes
`(I_f, I_m)`: an infectious male infects females at rate `β_{m→f} (S_f⁰ + (1 - ε_f) V_f⁰) / N_m^*`
and an infectious female infects males at rate `β_{f→m} (S_m⁰ + (1 - ε_m) V_m⁰) / N_f^*`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (next-generation method). -/
noncomputable def newInfectionMatrix (p : Params) (uf um : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, p.βmf * (dfe p uf um (.inr (.inl 0)) + (1 - p.εf) * dfe p uf um (.inr (.inl 1))) / p.Nm;
    p.βfm * (dfe p uf um (.inr (.inr 0)) + (1 - p.εm) * dfe p uf um (.inr (.inr 1))) / p.Nf, 0]

/-- **Transition matrix** `V = diag(α_f + d_f, α_m + d_m)` of the infected classes.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (next-generation method). -/
def transitionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![p.αf + p.df, p.αm + p.dm]

/-- **Next-generation matrix** `K = F V⁻¹`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (4). -/
noncomputable def nextGenerationMatrix (p : Params) (uf um : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  newInfectionMatrix p uf um * (transitionMatrix p)⁻¹

/-! ### The Jacobian at the disease-free equilibrium -/

/-- **Coupling block** of the Jacobian at the disease-free equilibrium: the derivatives of the
susceptible and vaccinated rates `(S_f, V_f, S_m, V_m)` with respect to `(I_f, I_m)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), linearized at `E₀`. -/
noncomputable def couplingBlock (p : Params) (uf um : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
  Matrix.of (Sum.elim
    ![![p.αf, -(p.βmf * dfe p uf um (.inr (.inl 0)) / p.Nm)],
      ![0, -((1 - p.εf) * p.βmf * dfe p uf um (.inr (.inl 1)) / p.Nm)]]
    ![![-(p.βfm * dfe p uf um (.inr (.inr 0)) / p.Nf), p.αm],
      ![-((1 - p.εm) * p.βfm * dfe p uf um (.inr (.inr 1)) / p.Nf), 0]])

/-- **Uninfected block of one sex**, `[[-(u + d), θ], [u, -(d + θ)]]`: the derivatives of
`(Ṡ_k, V̇_k)` with respect to `(S_k, V_k)` at the disease-free equilibrium.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), linearized at `E₀`. -/
def uninfectedBlock (d θ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-(u + d), θ; u, -(d + θ)]

/-- **Jacobian at the disease-free equilibrium**, `[[F - V, 0], [C, D]]` with `C` the coupling
block and `D` block diagonal with the uninfected blocks of females and males.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), linearized at `E₀`. -/
noncomputable def jacobian (p : Params) (uf um : ℝ) : Matrix Idx Idx ℝ :=
  fromBlocks (newInfectionMatrix p uf um - transitionMatrix p) 0 (couplingBlock p uf um)
    (fromBlocks (uninfectedBlock p.df p.θf uf) 0 0 (uninfectedBlock p.dm p.θm um))

/-! ### Basic facts -/

variable {p : Params} {uf um : ℝ}

private theorem denom_pos {d θ u : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    0 < u + d + θ := by linarith

/-- **The fractions add up to one.** If `u + d + θ ≠ 0`, then `s⁰ + v⁰ = 1`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (3). -/
theorem susceptibleFraction_add_vaccinatedFraction {d θ u : ℝ} (h : u + d + θ ≠ 0) :
    susceptibleFraction d θ u + vaccinatedFraction d θ u = 1 := by
  rw [susceptibleFraction, vaccinatedFraction, ← add_div, div_eq_one_iff_eq h]
  ring

/-- **The effective susceptible fraction is `1 - ε v⁰`.** If `u + d + θ ≠ 0`, then
`s⁰ + (1 - ε) v⁰ = 1 - ε v⁰`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eqs. (3) and (5). -/
theorem effectiveFraction_eq {d θ ε u : ℝ} (h : u + d + θ ≠ 0) :
    effectiveFraction d θ ε u = 1 - ε * vaccinatedFraction d θ u := by
  rw [effectiveFraction]
  linear_combination susceptibleFraction_add_vaccinatedFraction (d := d) (θ := θ) (u := u) h

/-- **Without vaccination the whole population is susceptible.** If `d + θ ≠ 0`, then the
effective susceptible fraction at `u = 0` is `1`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2, after Eq. (3). -/
theorem effectiveFraction_zero {d θ ε : ℝ} (h : d + θ ≠ 0) : effectiveFraction d θ ε 0 = 1 := by
  simp [effectiveFraction, susceptibleFraction, vaccinatedFraction, h]

private theorem vaccinatedFraction_nonneg {d θ u : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    0 ≤ vaccinatedFraction d θ u :=
  div_nonneg hu (denom_pos hd hθ hu).le

private theorem vaccinatedFraction_lt_one {d θ u : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    vaccinatedFraction d θ u < 1 :=
  (div_lt_one (denom_pos hd hθ hu)).2 (by linarith)

private theorem effectiveFraction_pos {d θ ε u : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hu : 0 ≤ u)
    (hε : ε ≤ 1) : 0 < effectiveFraction d θ ε u := by
  rw [effectiveFraction_eq (denom_pos hd hθ hu).ne']
  have h0 := vaccinatedFraction_nonneg hd hθ hu
  have h1 := vaccinatedFraction_lt_one (u := u) hd hθ hu
  nlinarith

private theorem dfe_effective_f (p : Params) (uf um : ℝ) :
    dfe p uf um (.inr (.inl 0)) + (1 - p.εf) * dfe p uf um (.inr (.inl 1)) =
      effectiveFraction p.df p.θf p.εf uf * p.Nf := by
  simp only [dfe, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    effectiveFraction]
  ring

private theorem dfe_effective_m (p : Params) (uf um : ℝ) :
    dfe p uf um (.inr (.inr 0)) + (1 - p.εm) * dfe p uf um (.inr (.inr 1)) =
      effectiveFraction p.dm p.θm p.εm um * p.Nm := by
  simp only [dfe, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, effectiveFraction]
  ring

/-! ### The disease-free equilibrium is the equilibrium without infection -/

/-- **Disease-free equilibrium of the two-sex STI vaccination model, as a statement.**
For admissible parameters and `u_f, u_m ≥ 0`,
the vector field vanishes at `E₀`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (the disease-free equilibrium `E₀`). -/
theorem field_dfe (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    field p uf um (dfe p uf um) = 0 := by
  have hf := (denom_pos hp.df_pos hp.θf_nonneg huf).ne'
  have hm := (denom_pos hp.dm_pos hp.θm_nonneg hum).ne'
  funext i
  rcases i with i | i | i <;> fin_cases i <;>
    simp [field, dfe, infectedRate, susceptibleRate, vaccinatedRate, forceOnFemales,
      forceOnMales, susceptibleFraction, vaccinatedFraction] <;>
    field_simp <;> ring

/-- **Uniqueness of the disease-free equilibrium.** For admissible parameters and
`u_f, u_m ≥ 0`, an equilibrium with `I_f = I_m = 0` is `E₀`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (the disease-free equilibrium `E₀`). -/
theorem eq_dfe_of_field_eq_zero (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) {x : Idx → ℝ}
    (hx : field p uf um x = 0) (hIf : x (.inl 0) = 0) (hIm : x (.inl 1) = 0) :
    x = dfe p uf um := by
  have hf := denom_pos hp.df_pos hp.θf_nonneg huf
  have hm := denom_pos hp.dm_pos hp.θm_nonneg hum
  have e1 := congrFun hx (.inr (.inl 0))
  have e2 := congrFun hx (.inr (.inl 1))
  have e3 := congrFun hx (.inr (.inr 0))
  have e4 := congrFun hx (.inr (.inr 1))
  simp only [field, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
    susceptibleRate, vaccinatedRate, forceOnFemales, forceOnMales, hIf, hIm, Pi.zero_apply]
    at e1 e2 e3 e4
  have hSf : p.df * (x (.inr (.inl 0)) * (uf + p.df + p.θf) - (p.df + p.θf) * p.Nf) = 0 := by
    linear_combination (-(p.df + p.θf)) * e1 - p.θf * e2
  have hSm : p.dm * (x (.inr (.inr 0)) * (um + p.dm + p.θm) - (p.dm + p.θm) * p.Nm) = 0 := by
    linear_combination (-(p.dm + p.θm)) * e3 - p.θm * e4
  have hSf' := (mul_eq_zero.1 hSf).resolve_left hp.df_pos.ne'
  have hSm' := (mul_eq_zero.1 hSm).resolve_left hp.dm_pos.ne'
  have hVf : (p.df + p.θf) * (x (.inr (.inl 1)) * (uf + p.df + p.θf) - uf * p.Nf) = 0 := by
    linear_combination (-(uf + p.df + p.θf)) * e2 + uf * hSf'
  have hVm : (p.dm + p.θm) * (x (.inr (.inr 1)) * (um + p.dm + p.θm) - um * p.Nm) = 0 := by
    linear_combination (-(um + p.dm + p.θm)) * e4 + um * hSm'
  have hVf' := (mul_eq_zero.1 hVf).resolve_left (by linarith [hp.df_pos, hp.θf_nonneg])
  have hVm' := (mul_eq_zero.1 hVm).resolve_left (by linarith [hp.dm_pos, hp.θm_nonneg])
  funext i
  rcases i with i | i | i <;> fin_cases i <;>
    simp only [dfe, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, susceptibleFraction, vaccinatedFraction]
  · simpa using hIf
  · simpa using hIm
  · rw [div_mul_eq_mul_div, eq_div_iff hf.ne']
    linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hf.ne']
    linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hm.ne']
    linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hm.ne']
    linarith

/-! ### Reproduction numbers -/

/-- **The basic reproduction number** (Eq. (6)). For admissible parameters,
`R₀ = √(β_{f→m} / (α_f + d_f) · β_{m→f} / (α_m + d_m))`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (6). -/
theorem basicReproductionNumber_eq (hp : p.Valid) :
    basicReproductionNumber p =
      Real.sqrt (p.βfm / (p.αf + p.df) * (p.βmf / (p.αm + p.dm))) := by
  rw [basicReproductionNumber, controlReproductionNumber,
    effectiveFraction_zero (d := p.dm) (θ := p.θm) (by linarith [hp.dm_pos, hp.θm_nonneg]),
    effectiveFraction_zero (d := p.df) (θ := p.θf) (by linarith [hp.df_pos, hp.θf_nonneg]),
    mul_one, mul_one]

/-- **Vaccination lowers the reproduction number.** For admissible parameters, positive
transmission rates, vaccination rates `u_f, u_m > 0` and vaccine effectiveness
`ε_f, ε_m > 0`, `R_c(u_f, u_m) < R₀`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (6). -/
theorem controlReproductionNumber_lt_basicReproductionNumber (hp : p.Valid) (huf : 0 < uf)
    (hum : 0 < um) (hεf : 0 < p.εf) (hεm : 0 < p.εm) (hβfm : 0 < p.βfm) (hβmf : 0 < p.βmf) :
    controlReproductionNumber p uf um < basicReproductionNumber p := by
  rw [basicReproductionNumber_eq hp, controlReproductionNumber]
  have hγf : 0 < p.αf + p.df := by linarith [hp.αf_nonneg, hp.df_pos]
  have hγm : 0 < p.αm + p.dm := by linarith [hp.αm_nonneg, hp.dm_pos]
  have hef := effectiveFraction_pos hp.df_pos hp.θf_nonneg huf.le hp.εf_le_one
  have hem := effectiveFraction_pos hp.dm_pos hp.θm_nonneg hum.le hp.εm_le_one
  have hef1 : effectiveFraction p.df p.θf p.εf uf < 1 := by
    rw [effectiveFraction_eq (denom_pos hp.df_pos hp.θf_nonneg huf.le).ne']
    have : 0 < vaccinatedFraction p.df p.θf uf :=
      div_pos huf (denom_pos hp.df_pos hp.θf_nonneg huf.le)
    nlinarith
  have hem1 : effectiveFraction p.dm p.θm p.εm um < 1 := by
    rw [effectiveFraction_eq (denom_pos hp.dm_pos hp.θm_nonneg hum.le).ne']
    have : 0 < vaccinatedFraction p.dm p.θm um :=
      div_pos hum (denom_pos hp.dm_pos hp.θm_nonneg hum.le)
    nlinarith
  have hB : 0 < p.βfm / (p.αf + p.df) * (p.βmf / (p.αm + p.dm)) := by positivity
  apply Real.sqrt_lt_sqrt (by positivity)
  have hprod : effectiveFraction p.dm p.θm p.εm um * effectiveFraction p.df p.θf p.εf uf < 1 := by
    nlinarith
  calc p.βfm * effectiveFraction p.dm p.θm p.εm um / (p.αf + p.df) *
        (p.βmf * effectiveFraction p.df p.θf p.εf uf / (p.αm + p.dm))
      = p.βfm / (p.αf + p.df) * (p.βmf / (p.αm + p.dm)) *
          (effectiveFraction p.dm p.θm p.εm um * effectiveFraction p.df p.θf p.εf uf) := by ring
    _ < p.βfm / (p.αf + p.df) * (p.βmf / (p.αm + p.dm)) * 1 := by gcongr
    _ = _ := mul_one _

private theorem sq_controlReproductionNumber (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    controlReproductionNumber p uf um ^ 2 =
      p.βfm * effectiveFraction p.dm p.θm p.εm um / (p.αf + p.df) *
        (p.βmf * effectiveFraction p.df p.θf p.εf uf / (p.αm + p.dm)) := by
  have hγf : 0 < p.αf + p.df := by linarith [hp.αf_nonneg, hp.df_pos]
  have hγm : 0 < p.αm + p.dm := by linarith [hp.αm_nonneg, hp.dm_pos]
  have hef := effectiveFraction_pos hp.df_pos hp.θf_nonneg huf hp.εf_le_one
  have hem := effectiveFraction_pos hp.dm_pos hp.θm_nonneg hum hp.εm_le_one
  have := hp.βfm_nonneg
  have := hp.βmf_nonneg
  rw [controlReproductionNumber, Real.sq_sqrt (by positivity)]

/-- **Vaccinating females only.** For admissible parameters and `u_f ≥ 0`,
`R_c(u_f, 0)² = R₀² (s_f⁰ + (1 - ε_f) v_f⁰) = R₀² (1 - ε_f v_f⁰)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5) with `u_m = 0`. -/
theorem sq_controlReproductionNumber_females (hp : p.Valid) (huf : 0 ≤ uf) :
    controlReproductionNumber p uf 0 ^ 2 =
      basicReproductionNumber p ^ 2 * (1 - p.εf * vaccinatedFraction p.df p.θf uf) := by
  rw [basicReproductionNumber, sq_controlReproductionNumber hp huf le_rfl,
    sq_controlReproductionNumber hp le_rfl le_rfl,
    effectiveFraction_zero (d := p.dm) (θ := p.θm) (by linarith [hp.dm_pos, hp.θm_nonneg]),
    effectiveFraction_zero (d := p.df) (θ := p.θf) (by linarith [hp.df_pos, hp.θf_nonneg]),
    effectiveFraction_eq (denom_pos hp.df_pos hp.θf_nonneg huf).ne']
  ring

/-- **Vaccinating males only.** For admissible parameters and `u_m ≥ 0`,
`R_c(0, u_m)² = R₀² (s_m⁰ + (1 - ε_m) v_m⁰) = R₀² (1 - ε_m v_m⁰)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5) with `u_f = 0`. -/
theorem sq_controlReproductionNumber_males (hp : p.Valid) (hum : 0 ≤ um) :
    controlReproductionNumber p 0 um ^ 2 =
      basicReproductionNumber p ^ 2 * (1 - p.εm * vaccinatedFraction p.dm p.θm um) := by
  rw [basicReproductionNumber, sq_controlReproductionNumber hp le_rfl hum,
    sq_controlReproductionNumber hp le_rfl le_rfl,
    effectiveFraction_zero (d := p.dm) (θ := p.θm) (by linarith [hp.dm_pos, hp.θm_nonneg]),
    effectiveFraction_zero (d := p.df) (θ := p.θf) (by linarith [hp.df_pos, hp.θf_nonneg]),
    effectiveFraction_eq (denom_pos hp.dm_pos hp.θm_nonneg hum).ne']
  ring

private theorem lt_one_of_sq {R R0 e v : ℝ} (hR : 0 ≤ R) (hsq : R ^ 2 = R0 ^ 2 * (1 - e * v))
    (he : 0 < e) (hv : (1 - (R0 ^ 2)⁻¹) / e < v) : R < 1 := by
  have hlt : R ^ 2 < 1 := by
    rcases (sq_nonneg R0).eq_or_lt with h0 | h0
    · rw [hsq, ← h0]
      norm_num
    · rw [div_lt_iff₀ he] at hv
      have : R0 ^ 2 * (1 - e * v) < R0 ^ 2 * (R0 ^ 2)⁻¹ := by
        apply mul_lt_mul_of_pos_left _ h0
        linarith
      rwa [mul_inv_cancel₀ h0.ne', ← hsq] at this
  nlinarith

/-- **Female-only coverage threshold.** For admissible parameters, `u_f ≥ 0` and `ε_f > 0`, a
female vaccinated fraction `v_f⁰ > (1 - R₀⁻²) / ε_f` pushes `R_c(u_f, 0)` below `1`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5) with `u_m = 0`. -/
theorem controlReproductionNumber_lt_one_of_females (hp : p.Valid) (huf : 0 ≤ uf)
    (hεf : 0 < p.εf)
    (hv : (1 - (basicReproductionNumber p ^ 2)⁻¹) / p.εf < vaccinatedFraction p.df p.θf uf) :
    controlReproductionNumber p uf 0 < 1 :=
  lt_one_of_sq (Real.sqrt_nonneg _) (sq_controlReproductionNumber_females hp huf) hεf hv

/-- **Male-only coverage threshold.** For admissible parameters, `u_m ≥ 0` and `ε_m > 0`, a male
vaccinated fraction `v_m⁰ > (1 - R₀⁻²) / ε_m` pushes `R_c(0, u_m)` below `1`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (5) with `u_f = 0`. -/
theorem controlReproductionNumber_lt_one_of_males (hp : p.Valid) (hum : 0 ≤ um)
    (hεm : 0 < p.εm)
    (hv : (1 - (basicReproductionNumber p ^ 2)⁻¹) / p.εm < vaccinatedFraction p.dm p.θm um) :
    controlReproductionNumber p 0 um < 1 :=
  lt_one_of_sq (Real.sqrt_nonneg _) (sq_controlReproductionNumber_males hp hum) hεm hv

/-! ### The next-generation matrix and `R_c` -/

/-- **The next-generation matrix** (Eq. (4)). For admissible parameters, `K = F V⁻¹` is
anti-diagonal, with `K₀₁ = β_{m→f} (S_f⁰ + (1 - ε_f) V_f⁰) / ((α_m + d_m) N_m^*)` and
`K₁₀ = β_{f→m} (S_m⁰ + (1 - ε_m) V_m⁰) / ((α_f + d_f) N_f^*)`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eq. (4). -/
theorem nextGenerationMatrix_eq (hp : p.Valid) :
    nextGenerationMatrix p uf um =
      !![0, p.βmf * (dfe p uf um (.inr (.inl 0)) + (1 - p.εf) * dfe p uf um (.inr (.inl 1))) /
          ((p.αm + p.dm) * p.Nm);
        p.βfm * (dfe p uf um (.inr (.inr 0)) + (1 - p.εm) * dfe p uf um (.inr (.inr 1))) /
          ((p.αf + p.df) * p.Nf), 0] := by
  have hγf : p.αf + p.df ≠ 0 := by linarith [hp.αf_nonneg, hp.df_pos]
  have hγm : p.αm + p.dm ≠ 0 := by linarith [hp.αm_nonneg, hp.dm_pos]
  have hinv : (transitionMatrix p)⁻¹ = diagonal ![(p.αf + p.df)⁻¹, (p.αm + p.dm)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transitionMatrix, hγf, hγm]
  have hNf := hp.Nf_pos.ne'
  have hNm := hp.Nm_pos.ne'
  rw [nextGenerationMatrix, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix, Matrix.mul_diagonal] <;> field_simp

/-- **`F` is entrywise nonnegative.** For admissible parameters and `u_f, u_m ≥ 0`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (next-generation method). -/
theorem newInfectionMatrix_nonneg (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    ∀ i j, 0 ≤ newInfectionMatrix p uf um i j := by
  have hef := effectiveFraction_pos hp.df_pos hp.θf_nonneg huf hp.εf_le_one
  have hem := effectiveFraction_pos hp.dm_pos hp.θm_nonneg hum hp.εm_le_one
  have := hp.βfm_nonneg
  have := hp.βmf_nonneg
  have := hp.Nf_pos
  have := hp.Nm_pos
  intro i j
  fin_cases i <;> fin_cases j
  · exact le_refl (0 : ℝ)
  · change 0 ≤ p.βmf * (dfe p uf um (.inr (.inl 0)) + (1 - p.εf) * dfe p uf um (.inr (.inl 1))) /
      p.Nm
    rw [dfe_effective_f]
    positivity
  · change 0 ≤ p.βfm * (dfe p uf um (.inr (.inr 0)) + (1 - p.εm) * dfe p uf um (.inr (.inr 1))) /
      p.Nf
    rw [dfe_effective_m]
    positivity
  · exact le_refl (0 : ℝ)

/-- **`V` is a nonsingular M-matrix.** For admissible parameters,
`V = diag(α_f + d_f, α_m + d_m)` has a positive diagonal.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (next-generation method). -/
theorem transitionMatrix_isNonsingularMMatrix (hp : p.Valid) :
    (transitionMatrix p).IsNonsingularMMatrix :=
  Matrix.isNonsingularMMatrix_diagonal fun i => by
    fin_cases i
    · simpa using (by linarith [hp.αf_nonneg, hp.df_pos] : 0 < p.αf + p.df)
    · simpa using (by linarith [hp.αm_nonneg, hp.dm_pos] : 0 < p.αm + p.dm)

-- The spectral radius of `[[0, a], [b, 0]]` with `a b ≥ 0` is `√(a b)`: reindexed to the block
-- anti-diagonal matrix `[[0, (a)], [(b), 0]]` on `Fin 1 ⊕ Fin 1`, its square is the spectral
-- radius `|a b|` of the `1 × 1` matrix `(a b)`.
private theorem toReal_spectralRadius_antidiag {a b : ℝ} (hab : 0 ≤ a * b) :
    (spectralRadius ℂ ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ))).toReal = Real.sqrt (a * b) := by
  set M := (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)
  set e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  have hre : Matrix.reindexAlgEquiv ℂ ℂ e M =
      fromBlocks 0 ((!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ))
        ((!![b] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hρ : spectralRadius ℂ M = spectralRadius ℂ (Matrix.reindexAlgEquiv ℂ ℂ e M) := by
    simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, AlgEquiv.spectrum_eq]
  have hAB : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ) *
      (!![b] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ) =
        ((a * b) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have h2 : (spectralRadius ℂ M).toReal ^ 2 = a * b := by
    rw [← ENNReal.toReal_pow, hρ, hre, Matrix.spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq, hAB,
      spectralRadius, quasispectrum_eq_spectrum_union_zero, Matrix.spectrum_smul_one,
      Set.union_singleton, iSup_insert, iSup_singleton]
    simpa using abs_of_nonneg hab
  rw [← h2, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- **`R_c` is the spectral radius of the next-generation matrix.** For admissible parameters and
`u_f, u_m ≥ 0`, `ρ(F V⁻¹) = R_c(u_f, u_m)`: the spectral radius of the anti-diagonal matrix `K`
is the geometric mean of its two entries, and the population sizes cancel in their product.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Eqs. (4)–(5). -/
theorem R0_eq_controlReproductionNumber (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    R0 (newInfectionMatrix p uf um) (transitionMatrix p) = controlReproductionNumber p uf um := by
  have hγf : 0 < p.αf + p.df := by linarith [hp.αf_nonneg, hp.df_pos]
  have hγm : 0 < p.αm + p.dm := by linarith [hp.αm_nonneg, hp.dm_pos]
  have hef := effectiveFraction_pos hp.df_pos hp.θf_nonneg huf hp.εf_le_one
  have hem := effectiveFraction_pos hp.dm_pos hp.θm_nonneg hum hp.εm_le_one
  have := hp.βfm_nonneg
  have := hp.βmf_nonneg
  have hNf := hp.Nf_pos
  have hNm := hp.Nm_pos
  have hK : newInfectionMatrix p uf um * (transitionMatrix p)⁻¹ = _ := nextGenerationMatrix_eq hp
  rw [R0, hK, dfe_effective_f, dfe_effective_m, toReal_spectralRadius_antidiag (by positivity),
    controlReproductionNumber]
  congr 1
  field_simp

/-! ### The Jacobian at the disease-free equilibrium -/

/-- **Linearization at the disease-free equilibrium.** The vector field has derivative
`[[F - V, 0], [C, D]]` at `E₀`, block lower triangular as in van den Driessche–Watmough's
Lemma 1.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Section 2.2 (next-generation method). -/
theorem hasFDerivAt_field_dfe (p : Params) (uf um : ℝ) :
    HasFDerivAt (field p uf um)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian p uf um))) (dfe p uf um) := by
  set E := dfe p uf um
  have hI : ∀ i, HasFDerivAt (fun x : Idx → ℝ => x i) (ContinuousLinearMap.proj i) E :=
    fun i => hasFDerivAt_apply (𝕜 := ℝ) i E
  rw [hasFDerivAt_pi']
  rintro (i | i | i) <;> fin_cases i
  · have h := (((hI (.inl 1)).const_mul (p.βmf / p.Nm)).mul
      ((hI (.inr (.inl 0))).add ((hI (.inr (.inl 1))).const_mul (1 - p.εf)))).sub
      ((hI (.inl 0)).const_mul (p.αf + p.df))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, infectedRate,
        forceOnFemales, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, newInfectionMatrix, transitionMatrix, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · have h := (((hI (.inl 0)).const_mul (p.βfm / p.Nf)).mul
      ((hI (.inr (.inr 0))).add ((hI (.inr (.inr 1))).const_mul (1 - p.εm)))).sub
      ((hI (.inl 1)).const_mul (p.αm + p.dm))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        infectedRate, forceOnMales, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, newInfectionMatrix, transitionMatrix, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · have h := ((((hasFDerivAt_const (p.df * p.Nf) E).sub
      ((((hI (.inl 1)).const_mul (p.βmf / p.Nm)).add (hasFDerivAt_const (uf + p.df) E)).mul
        (hI (.inr (.inl 0))))).add ((hI (.inl 0)).const_mul p.αf)).add
      ((hI (.inr (.inl 1))).const_mul p.θf))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inr, Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero,
        susceptibleRate, forceOnFemales, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, couplingBlock, uninfectedBlock, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · have h := (((hI (.inr (.inl 0))).const_mul uf).sub
      ((((hI (.inl 1)).const_mul (p.βmf / p.Nm)).const_mul (1 - p.εf)).mul
        (hI (.inr (.inl 1))))).sub ((hI (.inr (.inl 1))).const_mul (p.df + p.θf))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inr, Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, vaccinatedRate, forceOnFemales, Pi.mul_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, couplingBlock, uninfectedBlock, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · have h := ((((hasFDerivAt_const (p.dm * p.Nm) E).sub
      ((((hI (.inl 0)).const_mul (p.βfm / p.Nf)).add (hasFDerivAt_const (um + p.dm) E)).mul
        (hI (.inr (.inr 0))))).add ((hI (.inl 1)).const_mul p.αm)).add
      ((hI (.inr (.inr 1))).const_mul p.θm))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero, susceptibleRate,
        forceOnMales, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, couplingBlock, uninfectedBlock, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
  · have h := (((hI (.inr (.inr 0))).const_mul um).sub
      ((((hI (.inl 0)).const_mul (p.βfm / p.Nf)).const_mul (1 - p.εm)).mul
        (hI (.inr (.inr 1))))).sub ((hI (.inr (.inr 1))).const_mul (p.dm + p.θm))
    convert h using 1
    · funext y
      simp only [field, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        vaccinatedRate, forceOnMales, Pi.mul_apply, Pi.sub_apply]
      ring
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [E, jacobian, couplingBlock, uninfectedBlock, dfe, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring

private theorem contDiff_field (p : Params) (uf um : ℝ) : ContDiff ℝ 1 (field p uf um) := by
  rw [contDiff_pi]
  rintro (i | i | i) <;> fin_cases i <;>
    simp only [field, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, infectedRate, susceptibleRate, vaccinatedRate, forceOnFemales,
      forceOnMales] <;>
    fun_prop

/-- **Uninfected blocks are Hurwitz.** For `d > 0` and `θ, u ≥ 0`, every eigenvalue of the
uninfected block `[[-(u + d), θ], [u, -(d + θ)]]` has negative real part.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
system (1), linearized at `E₀`. -/
theorem uninfectedBlock_isHurwitz {d θ u : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    (uninfectedBlock d θ u).IsHurwitz := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
  constructor
  · simp [uninfectedBlock, Matrix.trace_fin_two]
    linarith
  · simp [uninfectedBlock, Matrix.det_fin_two]
    nlinarith

/-- **The threshold for the infected block.** For admissible parameters and `u_f, u_m ≥ 0`,
`F - V` is Hurwitz iff `R_c < 1`, and has an eigenvalue with positive real part iff `R_c > 1`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1 and Eq. (5). -/
theorem isHurwitz_sub_iff_and_exists_re_pos_iff (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    ((newInfectionMatrix p uf um - transitionMatrix p).IsHurwitz ↔
        controlReproductionNumber p uf um < 1) ∧
      ((∃ μ ∈ spectrum ℂ ((newInfectionMatrix p uf um - transitionMatrix p).map
          (algebraMap ℝ ℂ)), 0 < μ.re) ↔ 1 < controlReproductionNumber p uf um) := by
  rw [← R0_eq_controlReproductionNumber hp huf hum]
  exact ⟨isHurwitz_sub_iff_R0_lt_one (newInfectionMatrix_nonneg hp huf hum)
      (transitionMatrix_isNonsingularMMatrix hp),
    exists_re_pos_iff_one_lt_R0 (newInfectionMatrix_nonneg hp huf hum)
      (transitionMatrix_isNonsingularMMatrix hp)⟩

/-! ### Lyapunov's indirect method with existence -/

-- A `C¹` field agrees near `E` with a globally Lipschitz field, so forward solutions exist from
-- every initial state while they stay near `E`.
private theorem exists_lipschitz_extension {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ}
    {E : ι → ℝ} (hC : ContDiffAt ℝ 1 f E) :
    ∃ ρ > 0, ∃ g : (ι → ℝ) → ι → ℝ, ∃ K, LipschitzWith K g ∧
      ∀ y, ‖y - E‖ ≤ ρ → g y = f y := by
  obtain ⟨K, U, hU, hLip⟩ := hC.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : Metric.closedBall E (ρ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨g, hgLip, hgEq⟩ := (hLip.mono hsub).extend_pi
  refine ⟨ρ / 2, by linarith, g, K, hgLip, fun y hy => (hgEq ?_).symm⟩
  rwa [Metric.mem_closedBall, dist_eq_norm]

-- Lyapunov's indirect method with existence: at a zero `E` of a field that is `C¹` near `E`, with
-- Hurwitz Jacobian `J` at `E`, initial states near `E` have forward solutions, and all forward
-- solutions from them decay to `E` exponentially.
private theorem exists_solution_and_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {E : ι → ℝ} {J : Matrix ι ι ℝ} (hfE : f E = 0)
    (hfJ : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) E)
    (hJ : J.IsHurwitz) (hC : ContDiffAt ℝ 1 f E) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : ι → ℝ, ‖x₀ - E‖ < δ →
      (∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
      ∀ x : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (f (x t)) t) → x 0 = x₀ →
        ∀ t, 0 ≤ t → ‖x t - E‖ ≤ C * Real.exp (-(μ * t)) * ‖x₀ - E‖ := by
  obtain ⟨ρ, hρ, g, K, hgLip, hgEq⟩ := exists_lipschitz_extension hC
  have hgE : g E = 0 := by rw [hgEq E (by simp [hρ.le]), hfE]
  have hfg : f =ᶠ[𝓝 E] g := by
    filter_upwards [Metric.closedBall_mem_nhds E hρ] with z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hgEq z hz).symm
  have hgJ : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) E :=
    hfJ.congr_of_eventuallyEq hfg.symm
  obtain ⟨δ₁, C₁, μ₁, hδ₁, hC₁, hμ₁, hdec₁⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hgE hgJ hJ
  obtain ⟨δ₂, C₂, μ₂, hδ₂, hC₂, hμ₂, hdec₂⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hfE hfJ hJ
  refine ⟨min (min δ₁ δ₂) (ρ / (C₁ + 1)), C₂, μ₂, by positivity, hC₂, hμ₂,
    fun x₀ hx₀ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, -⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
        (fun _ => g) 0 x₀ K (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
    refine ⟨x, hx.1, fun t ht => ?_⟩
    have hlt1 : ‖x 0 - E‖ < δ₁ := by
      rw [hx.1]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hdec := hdec₁ x (fun s _ => hx.2 s) hlt1 t ht
    have h3 : ‖x₀ - E‖ < ρ / (C₁ + 1) := hx₀.trans_le (min_le_right _ _)
    have hin : ‖x t - E‖ ≤ ρ := by
      have hexp : Real.exp (-(μ₁ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h4 : (C₁ + 1) * ‖x₀ - E‖ ≤ ρ := by
        rw [lt_div_iff₀ (by linarith)] at h3
        linarith
      calc ‖x t - E‖ ≤ C₁ * Real.exp (-(μ₁ * t)) * ‖x 0 - E‖ := hdec
        _ ≤ C₁ * 1 * ‖x₀ - E‖ := by rw [hx.1]; gcongr
        _ ≤ ρ := by nlinarith [norm_nonneg (x₀ - E)]
    have := hx.2 t
    rwa [hgEq _ hin] at this
  · intro x hx h0 t ht
    have hlt2 : ‖x 0 - E‖ < δ₂ := by
      rw [h0]
      exact hx₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    simpa [h0] using hdec₂ x hx hlt2 t ht

/-! ### Theorem 1 -/

/-- **Local stability of the disease-free equilibrium below threshold** (Theorem 1, first half).
For admissible parameters, `u_f, u_m ≥ 0` and `R_c(u_f, u_m) < 1`, the disease-free equilibrium
is locally exponentially stable: there are `δ, C, μ > 0` such that from every initial state
within `δ` of `E₀` a forward solution exists, and every forward solution from such a state
satisfies `‖x(t) - E₀‖ ≤ C e^{-μ t} ‖x(0) - E₀‖` for `t ≥ 0`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1. -/
theorem dfe_locallyExponentiallyStable (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um)
    (hR : controlReproductionNumber p uf um < 1) :
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Idx → ℝ, ‖x₀ - dfe p uf um‖ < δ →
      (∃ x : ℝ → Idx → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) ∧
      ∀ x : ℝ → Idx → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) → x 0 = x₀ →
        ∀ t, 0 ≤ t → ‖x t - dfe p uf um‖ ≤ C * Real.exp (-(μ * t)) * ‖x₀ - dfe p uf um‖ := by
  refine exists_solution_and_decay (field_dfe hp huf hum) (hasFDerivAt_field_dfe p uf um) ?_
    (contDiff_field p uf um).contDiffAt
  exact isHurwitz_fromBlocks_zero₁₂_iff.2
    ⟨(isHurwitz_sub_iff_and_exists_re_pos_iff hp huf hum).1.2 hR,
      isHurwitz_fromBlocks_zero₁₂_iff.2
        ⟨uninfectedBlock_isHurwitz hp.df_pos hp.θf_nonneg huf,
          uninfectedBlock_isHurwitz hp.dm_pos hp.θm_nonneg hum⟩⟩

-- The quadratic form `W = b₀ γ_m u² + 2 a₀ b₀ u v + a₀ γ_f v²` along `u' = a v - γ_f u`,
-- `v' = b u - γ_m v`: with `a₀, b₀ > 0`, `γ_f, γ_m ≥ 0`, `a₀ b₀ ≥ γ_f γ_m`, `a, b` close to
-- `a₀, b₀` and `m ≤ min a₀ b₀ * (a₀ * b₀ - γ_f * γ_m)`, its derivative is at least `m (u² + v²)`.
private theorem le_deriv_quadratic {u v a b a0 b0 γf γm m ηa ηb : ℝ} (ha0 : 0 < a0)
    (hb0 : 0 < b0) (hγf : 0 ≤ γf) (hγm : 0 ≤ γm) (hD : 0 ≤ a0 * b0 - γf * γm)
    (hm : m ≤ min a0 b0 * (a0 * b0 - γf * γm)) (hDa : |a - a0| ≤ ηa) (hDb : |b - b0| ≤ ηb)
    (hη : (ηa + ηb) * (2 * a0 * b0 + a0 * γf + b0 * γm) ≤ m) :
    m * (u ^ 2 + v ^ 2) ≤
      b0 * γm * ((a * v - γf * u) * u + u * (a * v - γf * u)) +
        2 * a0 * b0 * ((a * v - γf * u) * v + u * (b * u - γm * v)) +
        a0 * γf * ((b * u - γm * v) * v + v * (b * u - γm * v)) := by
  have hid : b0 * γm * ((a * v - γf * u) * u + u * (a * v - γf * u)) +
        2 * a0 * b0 * ((a * v - γf * u) * v + u * (b * u - γm * v)) +
        a0 * γf * ((b * u - γm * v) * v + v * (b * u - γm * v)) =
      2 * b0 * (a0 * b0 - γf * γm) * u ^ 2 + 2 * a0 * (a0 * b0 - γf * γm) * v ^ 2 +
        ((a - a0) * (b0 * γm * (2 * u * v) + 2 * a0 * b0 * v ^ 2) +
          (b - b0) * (2 * a0 * b0 * u ^ 2 + a0 * γf * (2 * u * v))) := by ring
  rw [hid]
  have hS : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have h2uv : |2 * u * v| ≤ u ^ 2 + v ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (u + v)], by nlinarith [sq_nonneg (u - v)]⟩
  have hηa : 0 ≤ ηa := (abs_nonneg _).trans hDa
  have hηb : 0 ≤ ηb := (abs_nonneg _).trans hDb
  have hA : |b0 * γm * (2 * u * v) + 2 * a0 * b0 * v ^ 2| ≤
      (b0 * γm + 2 * a0 * b0) * (u ^ 2 + v ^ 2) := by
    calc _ ≤ |b0 * γm * (2 * u * v)| + |2 * a0 * b0 * v ^ 2| := abs_add_le _ _
      _ = b0 * γm * |2 * u * v| + 2 * a0 * b0 * v ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b0 * γm),
            abs_of_nonneg (by positivity : 0 ≤ 2 * a0 * b0 * v ^ 2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2uv (by positivity : 0 ≤ b0 * γm),
          mul_nonneg (by positivity : 0 ≤ 2 * a0 * b0) (sq_nonneg u)]
  have hB : |2 * a0 * b0 * u ^ 2 + a0 * γf * (2 * u * v)| ≤
      (2 * a0 * b0 + a0 * γf) * (u ^ 2 + v ^ 2) := by
    calc _ ≤ |2 * a0 * b0 * u ^ 2| + |a0 * γf * (2 * u * v)| := abs_add_le _ _
      _ = 2 * a0 * b0 * u ^ 2 + a0 * γf * |2 * u * v| := by
          rw [abs_mul (a0 * γf), abs_of_nonneg (by positivity : 0 ≤ a0 * γf),
            abs_of_nonneg (by positivity : 0 ≤ 2 * a0 * b0 * u ^ 2)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h2uv (by positivity : 0 ≤ a0 * γf),
          mul_nonneg (by positivity : 0 ≤ 2 * a0 * b0) (sq_nonneg v)]
  have hEa := neg_abs_le ((a - a0) * (b0 * γm * (2 * u * v) + 2 * a0 * b0 * v ^ 2))
  have hEb := neg_abs_le ((b - b0) * (2 * a0 * b0 * u ^ 2 + a0 * γf * (2 * u * v)))
  rw [abs_mul] at hEa hEb
  have hEa' := mul_le_mul hDa hA (abs_nonneg _) hηa
  have hEb' := mul_le_mul hDb hB (abs_nonneg _) hηb
  have h1 : m ≤ b0 * (a0 * b0 - γf * γm) :=
    hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD)
  have h2 : m ≤ a0 * (a0 * b0 - γf * γm) :=
    hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD)
  have hc1 : b0 * γm + 2 * a0 * b0 ≤ 2 * a0 * b0 + a0 * γf + b0 * γm := by
    nlinarith [mul_nonneg ha0.le hγf]
  have hc2 : 2 * a0 * b0 + a0 * γf ≤ 2 * a0 * b0 + a0 * γf + b0 * γm := by
    nlinarith [mul_nonneg hb0.le hγm]
  have h3 : ηa * (b0 * γm + 2 * a0 * b0) + ηb * (2 * a0 * b0 + a0 * γf) ≤ m := by
    nlinarith [mul_le_mul_of_nonneg_left hc1 hηa, mul_le_mul_of_nonneg_left hc2 hηb]
  linarith [mul_le_mul_of_nonneg_right h3 hS, mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg v)]

-- `|β (S + (1 - ε) V) / N - β (S₀ + (1 - ε) V₀) / N| ≤ 2 (β / N) r` when `β ≥ 0`, `N > 0`,
-- `S`, `V` are within `r` of `S₀`, `V₀` and `ε ∈ [0, 1]`.
private theorem abs_rate_sub_le {β N ε S V S0 V0 r : ℝ} (hβ : 0 ≤ β) (hN : 0 < N)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hS : |S - S0| ≤ r) (hV : |V - V0| ≤ r) :
    |β * (S + (1 - ε) * V) / N - β * (S0 + (1 - ε) * V0) / N| ≤ 2 * (β / N) * r := by
  have hβN : 0 ≤ β / N := div_nonneg hβ hN.le
  rw [show β * (S + (1 - ε) * V) / N - β * (S0 + (1 - ε) * V0) / N =
      β / N * ((S - S0) + (1 - ε) * (V - V0)) by ring, abs_mul, abs_of_nonneg hβN]
  have h : |(S - S0) + (1 - ε) * (V - V0)| ≤ 2 * r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]
    nlinarith [abs_nonneg (V - V0)]
  nlinarith [mul_le_mul_of_nonneg_left h hβN]


-- A function `W` with `W(0) > 0` whose derivative on `[0, ∞)` is at least `m S ≥ 0` while
-- `W ≤ K S` there, for `m, K > 0`, grows at least linearly, so it cannot stay bounded.
private theorem growth_contradiction {W S : ℝ → ℝ} {m Kw B : ℝ} (hm : 0 < m) (hKw : 0 < Kw)
    (hW0 : 0 < W 0) (hS : ∀ t, 0 ≤ S t)
    (hd : ∀ t, 0 ≤ t → ∃ w, HasDerivAt W w t ∧ m * S t ≤ w)
    (hle : ∀ t, 0 ≤ t → W t ≤ Kw * S t) (hB : ∀ t, 0 ≤ t → W t ≤ B) : False := by
  have hWc : ContinuousOn W (Set.Ici 0) := fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hgrow : ∀ c : ℝ, (∀ t, 0 ≤ t → c ≤ m * S t) → ∀ t, 0 ≤ t → W 0 + c * t ≤ W t := by
    intro c hc t ht
    have hmon : MonotoneOn (fun s => W s - c * s) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (hWc.sub (continuousOn_const.mul continuousOn_id)) (fun s hs => ?_) (fun s hs => ?_) <;>
        rw [interior_Ici] at hs
      · obtain ⟨w, hw, -⟩ := hd s (le_of_lt hs)
        have hd' : HasDerivAt (fun s => W s - c * s) (w - c) s :=
          (hw.sub ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)
        exact hd'.differentiableAt.differentiableWithinAt
      · obtain ⟨w, hw, hwm⟩ := hd s (le_of_lt hs)
        have hd' : HasDerivAt (fun s => W s - c * s) (w - c) s :=
          (hw.sub ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)
        rw [hd'.deriv]
        linarith [hc s (le_of_lt hs)]
    have h := hmon (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 ht) ht
    simp only [mul_zero, sub_zero] at h
    linarith
  have h0 := hgrow 0 fun t _ => mul_nonneg hm.le (hS t)
  obtain ⟨c, hc_def⟩ : ∃ c, c = m * (W 0 / Kw) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hlow : ∀ t, 0 ≤ t → c ≤ m * S t := fun t ht => by
    have h1 := h0 t ht
    have h2 := hle t ht
    have h3 : W 0 / Kw ≤ S t := by
      rw [div_le_iff₀ hKw]
      linarith
    rw [hc_def]
    exact mul_le_mul_of_nonneg_left h3 hm.le
  have h1 := hgrow c hlow ((|B| + 1) / c) (by positivity)
  have h2 := hB ((|B| + 1) / c) (by positivity)
  have h3 : c * ((|B| + 1) / c) = |B| + 1 := by field_simp
  linarith [le_abs_self B]

-- Above threshold, no forward solution with `I_f(0), I_m(0) > 0` stays in a small ball around
-- `E₀`: along it, `W = b₀ γ_m I_f² + 2 a₀ b₀ I_f I_m + a₀ γ_f I_m²` grows without bound.
private theorem exists_escape_radius (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um)
    (hR : 1 < controlReproductionNumber p uf um) :
    ∃ ε > 0, ∀ x : ℝ → Idx → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) →
      0 < x 0 (.inl 0) → 0 < x 0 (.inl 1) → ¬ ∀ t, 0 ≤ t → ‖x t - dfe p uf um‖ < ε := by
  have hγf : 0 < p.αf + p.df := by linarith [hp.αf_nonneg, hp.df_pos]
  have hγm : 0 < p.αm + p.dm := by linarith [hp.αm_nonneg, hp.dm_pos]
  have hNf := hp.Nf_pos
  have hNm := hp.Nm_pos
  have hβfm := hp.βfm_nonneg
  have hβmf := hp.βmf_nonneg
  have hef := effectiveFraction_pos hp.df_pos hp.θf_nonneg huf hp.εf_le_one
  have hem := effectiveFraction_pos hp.dm_pos hp.θm_nonneg hum hp.εm_le_one
  obtain ⟨a0, ha0_def⟩ : ∃ c, c = p.βmf * (dfe p uf um (.inr (.inl 0)) +
      (1 - p.εf) * dfe p uf um (.inr (.inl 1))) / p.Nm := ⟨_, rfl⟩
  obtain ⟨b0, hb0_def⟩ : ∃ c, c = p.βfm * (dfe p uf um (.inr (.inr 0)) +
      (1 - p.εm) * dfe p uf um (.inr (.inr 1))) / p.Nf := ⟨_, rfl⟩
  have ha0 : 0 ≤ a0 := by rw [ha0_def, dfe_effective_f]; positivity
  have hb0 : 0 ≤ b0 := by rw [hb0_def, dfe_effective_m]; positivity
  have hab : (p.αf + p.df) * (p.αm + p.dm) < a0 * b0 := by
    have h1 := (Real.lt_sqrt zero_le_one).1 hR
    rw [one_pow] at h1
    have h2 : a0 * b0 = (p.αf + p.df) * (p.αm + p.dm) *
        (p.βfm * effectiveFraction p.dm p.θm p.εm um / (p.αf + p.df) *
          (p.βmf * effectiveFraction p.df p.θf p.εf uf / (p.αm + p.dm))) := by
      rw [ha0_def, hb0_def, dfe_effective_f, dfe_effective_m]
      field_simp
    rw [h2]
    nlinarith [mul_pos hγf hγm]
  have hab0 : 0 < a0 * b0 := lt_of_le_of_lt (by positivity) hab
  have ha0' : 0 < a0 := lt_of_le_of_ne ha0 fun h => by
    rw [← h, zero_mul] at hab0
    exact lt_irrefl 0 hab0
  have hb0' : 0 < b0 := lt_of_le_of_ne hb0 fun h => by
    rw [← h, mul_zero] at hab0
    exact lt_irrefl 0 hab0
  have hD : 0 < a0 * b0 - (p.αf + p.df) * (p.αm + p.dm) := by linarith
  obtain ⟨m, hm_def⟩ : ∃ c, c = min a0 b0 * (a0 * b0 - (p.αf + p.df) * (p.αm + p.dm)) :=
    ⟨_, rfl⟩
  have hm : 0 < m := by rw [hm_def]; exact mul_pos (lt_min ha0' hb0') hD
  obtain ⟨K, hK_def⟩ : ∃ c, c = 2 * a0 * b0 + a0 * (p.αf + p.df) + b0 * (p.αm + p.dm) :=
    ⟨_, rfl⟩
  have hK : 0 < K := by rw [hK_def]; positivity
  obtain ⟨L, hL_def⟩ : ∃ c, c = p.βmf / p.Nm + p.βfm / p.Nf := ⟨_, rfl⟩
  have hL : 0 ≤ L := by rw [hL_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ c, c = m / (2 * (L + 1) * K) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hεK : 2 * L * ε * K ≤ m := by
    have h : ε * (2 * (L + 1) * K) = m := by rw [hε_def]; field_simp
    nlinarith
  refine ⟨ε, hε, fun x hsol hu0 hv0 hin => ?_⟩
  have hcomp : ∀ t, 0 ≤ t → ∀ i, |x t i - dfe p uf um i| ≤ ε := fun t ht i => by
    have := norm_le_pi_norm (x t - dfe p uf um) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans (hin t ht).le
  obtain ⟨Kw, hKw_def⟩ : ∃ c, c = b0 * (p.αm + p.dm) + a0 * b0 + a0 * (p.αf + p.df) := ⟨_, rfl⟩
  have hKw : 0 < Kw := by rw [hKw_def]; positivity
  have hWle : ∀ t, b0 * (p.αm + p.dm) * (x t (.inl 0) * x t (.inl 0)) +
      2 * a0 * b0 * (x t (.inl 0) * x t (.inl 1)) +
      a0 * (p.αf + p.df) * (x t (.inl 1) * x t (.inl 1)) ≤
        Kw * (x t (.inl 0) ^ 2 + x t (.inl 1) ^ 2) := fun t => by
    rw [hKw_def]
    nlinarith [mul_nonneg hab0.le (sq_nonneg (x t (.inl 0) - x t (.inl 1))),
      mul_nonneg (mul_nonneg hb0 hγm.le) (sq_nonneg (x t (.inl 1))),
      mul_nonneg (mul_nonneg ha0 hγf.le) (sq_nonneg (x t (.inl 0)))]
  refine growth_contradiction (W := fun t => b0 * (p.αm + p.dm) * (x t (.inl 0) * x t (.inl 0)) +
      2 * a0 * b0 * (x t (.inl 0) * x t (.inl 1)) +
      a0 * (p.αf + p.df) * (x t (.inl 1) * x t (.inl 1)))
    (S := fun t => x t (.inl 0) ^ 2 + x t (.inl 1) ^ 2) (B := Kw * (2 * ε ^ 2)) hm hKw
    (by positivity) (fun t => by positivity) (fun t ht => ?_) (fun t _ => ?_) (fun t ht => ?_)
  · set a := p.βmf * (x t (.inr (.inl 0)) + (1 - p.εf) * x t (.inr (.inl 1))) / p.Nm
    set b := p.βfm * (x t (.inr (.inr 0)) + (1 - p.εm) * x t (.inr (.inr 1))) / p.Nf
    have hu : HasDerivAt (fun s => x s (.inl 0))
        (a * x t (.inl 1) - (p.αf + p.df) * x t (.inl 0)) t := by
      convert hasDerivAt_pi.1 (hsol t ht) (.inl 0) using 1
      simp only [field, Sum.elim_inl, Matrix.cons_val_zero, infectedRate, forceOnFemales, a]
      ring
    have hv : HasDerivAt (fun s => x s (.inl 1))
        (b * x t (.inl 0) - (p.αm + p.dm) * x t (.inl 1)) t := by
      convert hasDerivAt_pi.1 (hsol t ht) (.inl 1) using 1
      simp only [field, Sum.elim_inl, Matrix.cons_val_one, Matrix.cons_val_zero, infectedRate,
        forceOnMales, b]
      ring
    have hra := abs_rate_sub_le hβmf hNm hp.εf_nonneg hp.εf_le_one
      (hcomp t ht (.inr (.inl 0))) (hcomp t ht (.inr (.inl 1)))
    have hrb := abs_rate_sub_le hβfm hNf hp.εm_nonneg hp.εm_le_one
      (hcomp t ht (.inr (.inr 0))) (hcomp t ht (.inr (.inr 1)))
    rw [← ha0_def] at hra
    rw [← hb0_def] at hrb
    refine ⟨_, (((hu.mul hu).const_mul _).add ((hu.mul hv).const_mul _)).add
      ((hv.mul hv).const_mul _), le_deriv_quadratic ha0' hb0' hγf.le hγm.le hD.le
        (le_of_eq hm_def) hra hrb ?_⟩
    rw [← hK_def]
    rw [hL_def] at hεK
    linarith
  · exact hWle t
  · have hu := hcomp t ht (.inl 0)
    have hv := hcomp t ht (.inl 1)
    have hE0 : dfe p uf um (.inl 0) = 0 := rfl
    have hE1 : dfe p uf um (.inl 1) = 0 := rfl
    rw [hE0, sub_zero] at hu
    rw [hE1, sub_zero] at hv
    have hu2 : x t (.inl 0) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
    have hv2 : x t (.inl 1) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 hv).1 (abs_le.1 hv).2
    exact (hWle t).trans (mul_le_mul_of_nonneg_left (by linarith) hKw.le)

/-- **Instability of the disease-free equilibrium above threshold** (Theorem 1, second half).
For admissible parameters, `u_f, u_m ≥ 0` and `R_c(u_f, u_m) > 1`, the disease-free equilibrium
is unstable: there is `ε > 0` such that every neighborhood of `E₀` contains a feasible initial
state whose solution, defined on some interval `[0, T]`, is at distance at least `ε` from `E₀` at
time `T`.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1. -/
theorem dfe_unstable (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um)
    (hR : 1 < controlReproductionNumber p uf um) :
    ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Idx → ℝ, ∃ T : ℝ, 0 ≤ T ∧ x 0 ∈ feasibleRegion p ∧
      ‖x 0 - dfe p uf um‖ < δ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field p uf um (x t)) t) ∧
      ε ≤ ‖x T - dfe p uf um‖ := by
  obtain ⟨ε₁, hε₁, hesc⟩ := exists_escape_radius hp huf hum hR
  obtain ⟨ρ, hρ, g, Kg, hgLip, hgEq⟩ :=
    exists_lipschitz_extension (E := dfe p uf um) (contDiff_field p uf um).contDiffAt
  refine ⟨min ε₁ ρ, lt_min hε₁ hρ, fun δ hδ => ?_⟩
  obtain ⟨ε, hε_def⟩ : ∃ c, c = min ε₁ ρ := ⟨_, rfl⟩
  rw [← hε_def]
  have hε : 0 < ε := by rw [hε_def]; exact lt_min hε₁ hρ
  have hερ : ε ≤ ρ := by rw [hε_def]; exact min_le_right _ _
  have hεε₁ : ε ≤ ε₁ := by rw [hε_def]; exact min_le_left _ _
  have hSf0 : 0 < dfe p uf um (.inr (.inl 0)) :=
    mul_pos (div_pos (by linarith [hp.df_pos, hp.θf_nonneg])
      (denom_pos hp.df_pos hp.θf_nonneg huf)) hp.Nf_pos
  have hSm0 : 0 < dfe p uf um (.inr (.inr 0)) :=
    mul_pos (div_pos (by linarith [hp.dm_pos, hp.θm_nonneg])
      (denom_pos hp.dm_pos hp.θm_nonneg hum)) hp.Nm_pos
  have hVf0 : 0 ≤ dfe p uf um (.inr (.inl 1)) :=
    mul_nonneg (vaccinatedFraction_nonneg hp.df_pos hp.θf_nonneg huf) hp.Nf_pos.le
  have hVm0 : 0 ≤ dfe p uf um (.inr (.inr 1)) :=
    mul_nonneg (vaccinatedFraction_nonneg hp.dm_pos hp.θm_nonneg hum) hp.Nm_pos.le
  obtain ⟨η, hη_def⟩ : ∃ c, c = min (δ / 2) (min (ε / 2)
      (min (dfe p uf um (.inr (.inl 0))) (dfe p uf um (.inr (.inr 0))))) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hη_def]
    exact lt_min (by linarith) (lt_min (by linarith) (lt_min hSf0 hSm0))
  have hηδ : η ≤ δ / 2 := by rw [hη_def]; exact min_le_left _ _
  have hηε : η ≤ ε / 2 := by rw [hη_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηSf : η ≤ dfe p uf um (.inr (.inl 0)) := by
    rw [hη_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηSm : η ≤ dfe p uf um (.inr (.inr 0)) := by
    rw [hη_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- The initial state moves `η` susceptibles of each sex to the infectious class.
  obtain ⟨x₀, hx₀_def⟩ : ∃ y : Idx → ℝ, y = Sum.elim ![η, η]
      (Sum.elim ![dfe p uf um (.inr (.inl 0)) - η, dfe p uf um (.inr (.inl 1))]
        ![dfe p uf um (.inr (.inr 0)) - η, dfe p uf um (.inr (.inr 1))]) := ⟨_, rfl⟩
  have hx₀E : ‖x₀ - dfe p uf um‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη.le).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, hx₀_def]
    rcases i with i | i | i <;> fin_cases i <;>
      simp only [dfe, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      constructor <;> linarith
  have hfeas : x₀ ∈ feasibleRegion p := by
    have htf := susceptibleFraction_add_vaccinatedFraction
      (denom_pos hp.df_pos hp.θf_nonneg huf).ne'
    have htm := susceptibleFraction_add_vaccinatedFraction
      (denom_pos hp.dm_pos hp.θm_nonneg hum).ne'
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hx₀_def]
      rcases i with i | i | i <;> fin_cases i <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> linarith
    · rw [hx₀_def]
      simp only [dfe, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p.Nf * htf
    · rw [hx₀_def]
      simp only [dfe, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination p.Nm * htm
  obtain ⟨x, ⟨hx0, hxd⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ Kg (hgLip.continuous.comp continuous_snd) (fun _ => hgLip)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  have hsol : ∀ t, ‖x t - dfe p uf um‖ ≤ ρ → HasDerivAt x (field p uf um (x t)) t :=
    fun t ht => by
      have := hxd t
      rwa [hgEq _ ht] at this
  have hnc : Continuous fun t => ‖x t - dfe p uf um‖ := (hxc.sub continuous_const).norm
  by_cases hne : {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖}.Nonempty
  · -- The first exit time from the `ε`-ball.
    have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖} :=
      (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hnc)
    have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖} := ⟨0, fun t ht => ht.1⟩
    have hT := hcl.csInf_mem hne hbdd
    have hbefore : ∀ t, 0 ≤ t → t < sInf {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖} →
        ‖x t - dfe p uf um‖ < ε := fun t ht0 htT => by
      by_contra h
      push Not at h
      exact absurd (csInf_le hbdd ⟨ht0, h⟩) (not_le.2 htT)
    have hT0 : 0 < sInf {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖} := by
      rcases hT.1.eq_or_lt with h | h
      · exfalso
        have := hT.2
        rw [← h, hx0] at this
        linarith
      · exact h
    have hle : ∀ t ∈ Set.Icc 0 (sInf {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖}),
        ‖x t - dfe p uf um‖ ≤ ε := by
      have hsub : Set.Ico 0 (sInf {t : ℝ | 0 ≤ t ∧ ε ≤ ‖x t - dfe p uf um‖}) ⊆
          {t | ‖x t - dfe p uf um‖ ≤ ε} := fun t ht => (hbefore t ht.1 ht.2).le
      have := (isClosed_le hnc continuous_const).closure_subset_iff.2 hsub
      rwa [closure_Ico hT0.ne] at this
    exact ⟨x, _, hT.1, hx0 ▸ hfeas, by rw [hx0]; linarith,
      fun t ht => hsol t ((hle t ht).trans hερ), hT.2⟩
  · -- Otherwise the solution stays in the `ε`-ball, which `exists_escape_radius` rules out.
    exfalso
    have hin : ∀ t, 0 ≤ t → ‖x t - dfe p uf um‖ < ε := fun t ht => by
      by_contra h
      push Not at h
      exact hne ⟨t, ht, h⟩
    refine hesc x (fun t ht => hsol t ((hin t ht).le.trans hερ)) ?_ ?_
      (fun t ht => (hin t ht).trans_le hεε₁)
    · rw [hx0, hx₀_def]
      exact hη
    · rw [hx0, hx₀_def]
      exact hη

/-- **Local asymptotic stability below threshold** (Theorem 1, first half, classical form). For
admissible parameters, `u_f, u_m ≥ 0` and `R_c(u_f, u_m) < 1`: forward solutions exist from all
initial states near `E₀`; every forward solution starting close enough to `E₀` stays within any
prescribed distance of it (Lyapunov stability); and every forward solution starting close enough
to `E₀` converges to it.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1. -/
theorem dfe_locallyAsymptoticallyStable (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um)
    (hR : controlReproductionNumber p uf um < 1) :
    (∃ δ > 0, ∀ x₀ : Idx → ℝ, ‖x₀ - dfe p uf um‖ < δ →
      ∃ x : ℝ → Idx → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Idx → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) → ‖x 0 - dfe p uf um‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - dfe p uf um‖ < ε) ∧
    (∃ δ > 0, ∀ x : ℝ → Idx → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) → ‖x 0 - dfe p uf um‖ < δ →
        Tendsto x atTop (𝓝 (dfe p uf um))) := by
  obtain ⟨δ, C, μ, hδ, hC, hμ, h⟩ := dfe_locallyExponentiallyStable hp huf hum hR
  refine ⟨⟨δ, hδ, fun x₀ hx₀ => (h x₀ hx₀).1⟩, fun ε hε => ⟨min δ (ε / (C + 1)),
    lt_min hδ (by positivity), fun x hx h0 t ht => ?_⟩, ⟨δ, hδ, fun x hx h0 => ?_⟩⟩
  · have hdec := (h (x 0) (h0.trans_le (min_le_left _ _))).2 x hx rfl t ht
    have hexp : Real.exp (-(μ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h1 : ‖x 0 - dfe p uf um‖ < ε / (C + 1) := h0.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    calc ‖x t - dfe p uf um‖ ≤ C * Real.exp (-(μ * t)) * ‖x 0 - dfe p uf um‖ := hdec
      _ ≤ C * 1 * ‖x 0 - dfe p uf um‖ := by gcongr
      _ < ε := by nlinarith [norm_nonneg (x 0 - dfe p uf um)]
  · have hdec := (h (x 0) h0).2 x hx rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => hdec t ht) ?_
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(μ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
    simpa using (hlim.const_mul C).mul_const ‖x 0 - dfe p uf um‖

/-- **Threshold dynamics of the disease-free equilibrium** (Theorem 1). For admissible parameters
and `u_f, u_m ≥ 0`: if `R_c(u_f, u_m) < 1`, then `E₀` is locally exponentially stable, with
forward solutions from all nearby initial states; if `R_c(u_f, u_m) > 1`, then `E₀` is unstable,
with feasible initial states arbitrarily close to `E₀` whose solutions reach a fixed distance from
it.

Source: Saldaña, Steindorf, Srivastav, Stollenwerk and Aguiar, J. Math. Biol. 86 (2023), 75,
Theorem 1. -/
theorem dfe_threshold (hp : p.Valid) (huf : 0 ≤ uf) (hum : 0 ≤ um) :
    (controlReproductionNumber p uf um < 1 →
      ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Idx → ℝ, ‖x₀ - dfe p uf um‖ < δ →
        (∃ x : ℝ → Idx → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) ∧
        ∀ x : ℝ → Idx → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (field p uf um (x t)) t) → x 0 = x₀ →
          ∀ t, 0 ≤ t →
            ‖x t - dfe p uf um‖ ≤ C * Real.exp (-(μ * t)) * ‖x₀ - dfe p uf um‖) ∧
    (1 < controlReproductionNumber p uf um →
      ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → Idx → ℝ, ∃ T : ℝ, 0 ≤ T ∧ x 0 ∈ feasibleRegion p ∧
        ‖x 0 - dfe p uf um‖ < δ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field p uf um (x t)) t) ∧
        ε ≤ ‖x T - dfe p uf um‖) :=
  ⟨dfe_locallyExponentiallyStable hp huf hum, dfe_unstable hp huf hum⟩

end Domains.Biology.Epidemiology.TwoSexSTIVaccination
