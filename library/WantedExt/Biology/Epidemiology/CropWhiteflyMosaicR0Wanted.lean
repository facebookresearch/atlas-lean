/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reproduction number of a crop–whitefly mosaic model with vertical biomass transmission

Chapwanya and Dumont model cassava mosaic disease with healthy and infected crop biomass
`H_p, I_p` (total `P = H_p + I_p`) and susceptible and infectious whiteflies `S_v, I_v`
(total `V = S_v + I_v`):

`H_p' = r_p(V) H_p - m_h P H_p - β_vp H_p I_v - k_p H_p`,
`I_p' = r_p(V) I_p + β_vp H_p I_v - m_i P I_p - γ I_p - k_p I_p`,
`S_v' = α_v(I_p) V - (μ₁ + μ₂ V) S_v - β_pv S_v I_p`,
`I_v' = β_pv S_v I_p - (μ₁ + μ₂ V) I_v`,

with biomass production `r_p(V) = r / (1 + φ V)`, which infected biomass passes on to new infected
biomass (vertical transmission), roguing rate `γ` and vector birth rate
`α_v(I_p) = α (1 + δ I_p / (1 + I_p))`. The state is indexed by `Fin 4`: `0` for `H_p`, `1` for
`I_p`, `2` for `S_v` and `3` for `I_v`. This module defines the model, its invariant region, its
equilibria and its next-generation reproduction number, and states its threshold properties.

## Main statements

* `cropWhiteflyMosaic_threshold`.

## References

* M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
  diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CropWhiteflyMosaicR0Wanted

open Filter Topology Set

noncomputable section

/-- **Parameters of the crop–whitefly mosaic model**: biomass maximal growth rate `r`, impact `φ`
of sap sucking per vector, maintenance rates `m_h` and `m_i` of healthy and infected biomass,
infection rate `β_vp`, roguing rate `γ`, whitefly rate of increase `α`, death rates `μ₁` and
`μ₂` (density dependent), acquisition rate `β_pv`, harvest rate `k_p` and boost `δ` of the vector
birth rate by diseased plants.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 2, system (1)
and Table 1. -/
structure Params where
  /-- Biomass maximal growth rate `r`. -/
  r : ℝ
  /-- Impact `φ` of sap sucking per vector. -/
  φ : ℝ
  /-- Maintenance rate `m_h` per unit of healthy biomass. -/
  mh : ℝ
  /-- Maintenance rate `m_i` per unit of infected biomass. -/
  mi : ℝ
  /-- Infection rate `β_vp` of biomass by infectious vectors. -/
  βvp : ℝ
  /-- Roguing rate `γ`. -/
  γ : ℝ
  /-- Whitefly rate of increase `α`. -/
  α : ℝ
  /-- Average death rate `μ₁` of vectors. -/
  μ₁ : ℝ
  /-- Density-dependent death rate `μ₂` of vectors. -/
  μ₂ : ℝ
  /-- Acquisition rate `β_pv` of the virus by vectors. -/
  βpv : ℝ
  /-- Harvest rate `k_p`. -/
  kp : ℝ
  /-- Boost `δ` of the vector birth rate by diseased plants. -/
  δ : ℝ

namespace Params

/-- The parameter assumptions of the well-posedness result: every rate positive except the
roguing rate `γ ≥ 0`, infected biomass at least as costly to maintain as healthy biomass
(`m_h ≤ m_i`), vectors that can grow in a healthy crop (`α_v(0) = α > μ₁`) and a crop that can
grow free of vectors (`r_p(0) = r > k_p`).

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Table 1 and
Theorem 3.1. -/
def Admissible (P : Params) : Prop :=
  0 < P.r ∧ 0 < P.φ ∧ 0 < P.mh ∧ P.mh ≤ P.mi ∧ 0 < P.βvp ∧ 0 ≤ P.γ ∧ 0 < P.α ∧ 0 < P.μ₁ ∧
    0 < P.μ₂ ∧ 0 < P.βpv ∧ 0 < P.kp ∧ 0 < P.δ ∧ P.μ₁ < P.α ∧ P.kp < P.r

/-- The biomass production rate `r_p(V) = r / (1 + φ V)`. For admissible parameters it is
decreasing on `V ≥ 0`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3. -/
def rp (P : Params) (V : ℝ) : ℝ := P.r / (1 + P.φ * V)

/-- The vector birth rate `α_v(I_p) = α (1 + δ I_p / (1 + I_p))`. For admissible parameters it
is increasing on `I_p ≥ 0`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3. -/
def αv (P : Params) (Ip : ℝ) : ℝ := P.α * (1 + P.δ * Ip / (1 + Ip))

/-- The vector field of the model at `x = (H_p, I_p, S_v, I_v)`, with `P = H_p + I_p` and
`V = S_v + I_v`: `(r_p(V) H_p - m_h P H_p - β_vp H_p I_v - k_p H_p,
r_p(V) I_p + β_vp H_p I_v - m_i P I_p - γ I_p - k_p I_p,
α_v(I_p) V - (μ₁ + μ₂ V) S_v - β_pv S_v I_p, β_pv S_v I_p - (μ₁ + μ₂ V) I_v)`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 2,
system (1). -/
def field (P : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let biomass := x 0 + x 1
  let vectors := x 2 + x 3
  ![P.rp vectors * x 0 - P.mh * biomass * x 0 - P.βvp * x 0 * x 3 - P.kp * x 0,
    P.rp vectors * x 1 + P.βvp * x 0 * x 3 - P.mi * biomass * x 1 - P.γ * x 1 - P.kp * x 1,
    P.αv (x 1) * vectors - (P.μ₁ + P.μ₂ * vectors) * x 2 - P.βpv * x 2 * x 1,
    P.βpv * x 2 * x 1 - (P.μ₁ + P.μ₂ * vectors) * x 3]

/-- The biomass bound `P† = (r_p(0) - k_p) / m_h`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Theorem 3.1. -/
def Pdagger (P : Params) : ℝ := (P.rp 0 - P.kp) / P.mh

/-- The vector bound `V† = (α (1 + δ) - μ₁) / μ₂`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Theorem 3.1. -/
def Vdagger (P : Params) : ℝ := (P.α * (1 + P.δ) - P.μ₁) / P.μ₂

/-- The biologically feasible region
`Ω = {(H_p, I_p, S_v, I_v) ∈ ℝ⁴₊ : H_p + I_p ≤ P†, S_v + I_v ≤ V†}`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Theorem 3.1. -/
def Omega (P : Params) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ P.Pdagger ∧ x 2 + x 3 ≤ P.Vdagger}

/-- The disease-free vector population `V* = (α_v(0) - μ₁) / μ₂`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def Vstar (P : Params) : ℝ := (P.αv 0 - P.μ₁) / P.μ₂

/-- The disease-free biomass `P* = (r_p(V*) - k_p) / m_h`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def Pstar (P : Params) : ℝ := (P.rp P.Vstar - P.kp) / P.mh

/-- The disease-free equilibrium `E_DFE = (P*, 0, V*, 0)`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def diseaseFree (P : Params) : Fin 4 → ℝ := ![P.Pstar, 0, P.Vstar, 0]

/-- The crop-free equilibrium `E₊ = (0, 0, V*, 0)`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.2. -/
def cropFree (P : Params) : Fin 4 → ℝ := ![0, 0, P.Vstar, 0]

/-- The vector-free equilibrium `E₊₊ = (P†, 0, 0, 0)`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.2. -/
def vectorFree (P : Params) : Fin 4 → ℝ := ![P.Pdagger, 0, 0, 0]

/-- The new-infection matrix `F = [[r_p(V*), β_vp P*], [β_pv V*, 0]]` of the infected compartments
`(I_p, I_v)` at the disease-free equilibrium, with vertical transmission `r_p(V) I_p` counted as
new infection.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def newInfectionMatrix (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.rp P.Vstar, P.βvp * P.Pstar; P.βpv * P.Vstar, 0]

/-- The transfer matrix `V = diag(m_i P* + γ + k_p, μ₁ + μ₂ V*)` of the infected compartments
`(I_p, I_v)` at the disease-free equilibrium.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def transferMatrix (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.mi * P.Pstar + P.γ + P.kp, 0; 0, P.μ₁ + P.μ₂ * P.Vstar]

/-- The basic reproduction number `R₀ = ρ(F V⁻¹)`, the library's `NextGenerationMatrix.R0` of the
new-infection and transfer matrices.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix P.transferMatrix

/-- The quantity `A = (m_i - m_h) P* + γ`: the extra removal of infected biomass, by maintenance
cost of infection and by roguing.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def extraRemoval (P : Params) : ℝ := (P.mi - P.mh) * P.Pstar + P.γ

/-- The vertical contribution `V₀ = r_p(V*) / ((m_i - m_h) P* + γ + r_p(V*))`, transmission through
the production of new infected biomass.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def V0 (P : Params) : ℝ := P.rp P.Vstar / (P.extraRemoval + P.rp P.Vstar)

/-- The horizontal contribution
`H₀ = β_pv β_vp P* V* / (α_v(0) ((m_i - m_h) P* + γ + r_p(V*)))`, plant–vector–plant
transmission.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1. -/
def H0 (P : Params) : ℝ :=
  P.βpv * P.βvp * P.Pstar * P.Vstar / (P.αv 0 * (P.extraRemoval + P.rp P.Vstar))

/-- The closed form `(V₀ + √(V₀² + 4 H₀)) / 2` of the basic reproduction number
for admissible parameters with `k_p < r_p(V*)`, eq. (5).

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.1,
eq. (5). -/
def R0Formula (P : Params) : ℝ := (P.V0 + Real.sqrt (P.V0 ^ 2 + 4 * P.H0)) / 2

/-- The threshold `J₀ = β_pv β_vp P* V* / (((m_i - m_h) P* + γ) α_v(0))` when the denominator
is nonzero (eq. (8)). At a zero denominator the Lean definition gives `J₀ = 0`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.2,
eq. (8). -/
def J0 (P : Params) : ℝ := P.βpv * P.βvp * P.Pstar * P.Vstar / (P.extraRemoval * P.αv 0)

/-- The reduced Jacobian `[[-((m_i - m_h) P* + γ), β_vp P*], [β_pv V*, -α_v(0)]]` of the infected
subsystem `(I_p, I_v)` at the disease-free equilibrium.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3.2. -/
def reducedJacobian (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-P.extraRemoval, P.βvp * P.Pstar; P.βpv * P.Vstar, -P.αv 0]

/-- Local asymptotic stability of an equilibrium `e`: forward solutions starting close enough to
`e` stay within any prescribed distance of it, and those starting close enough converge to it.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Theorem 3.2. -/
def IsLocallyAsymptoticallyStable (P : Params) (e : Fin 4 → ℝ) : Prop :=
  (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ ↦ P.field) (Ici 0) →
      dist (x 0) e < η → ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
    ∃ η > 0, ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ ↦ P.field) (Ici 0) →
      dist (x 0) e < η → Tendsto x atTop (𝓝 e)

/-- Instability of an equilibrium `e` of the dynamical system on `Ω`: for some `ε > 0`, every
neighbourhood of `e` contains an initial point of `Ω` from which a solution segment on some
interval `[0, T]`, staying in `Ω`, reaches distance `ε` from `e`.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Theorem 3.2 and
Proposition 3.1. -/
def IsUnstable (P : Params) (e : Fin 4 → ℝ) : Prop :=
  ∃ ε > 0, ∀ η > 0, ∃ x₀ ∈ P.Omega, ‖x₀ - e‖ < η ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivAt x (P.field (x t)) t) ∧
      (∀ t ∈ Icc 0 T, x t ∈ P.Omega) ∧ ε ≤ ‖x T - e‖

end Params

open Params

/-- **Reproduction number of a crop–whitefly mosaic model with vertical biomass transmission.**
For admissible parameters (`Admissible`: positive rates, roguing $\gamma \ge 0$, $m_h \le m_i$,
$\alpha_v(0) > \mu_1$ and $r_p(0) > k_p$):

* *Well-posedness.* From every point of
  $\Omega = \{H_p + I_p \le P^\dagger,\ S_v + I_v \le V^\dagger\} \cap \mathbb{R}^4_+$, with
  $P^\dagger = (r_p(0) - k_p)/m_h$ and $V^\dagger = (\alpha(1 + \delta) - \mu_1)/\mu_2$, there is a
  forward solution, it is unique on $[0, \infty)$, and every forward solution from $\Omega$ stays
  in $\Omega$.
* The vector-free equilibrium $(P^\dagger, 0, 0, 0)$ is unstable in $\Omega$ (`IsUnstable`).

For the remaining items assume moreover that the disease-free biomass is positive,
$P^* = (r_p(V^*) - k_p)/m_h > 0$, that is $r_p(V^*) > k_p$, as Section 3.1 of the source does.

* *Reproduction number.* $E_{DFE} = (P^*, 0, V^*, 0)$ is an equilibrium, and the next-generation
  reproduction number is $R_0 = \tfrac12\bigl(V_0 + \sqrt{V_0^2 + 4H_0}\bigr)$ with
  $V_0 = r_p(V^*)/((m_i - m_h)P^* + \gamma + r_p(V^*))$ and
  $H_0 = \beta_{pv}\beta_{vp}P^*V^*/(\alpha_v(0)[(m_i - m_h)P^* + \gamma + r_p(V^*)])$.
  $E_{DFE}$ is locally asymptotically stable if $R_0 < 1$ and unstable in $\Omega$ if $R_0 > 1$.
* With no roguing and no extra maintenance cost of infection ($\gamma = 0$, $m_i = m_h$),
  $V_0 = 1$ and $R_0 > 1$.
* The crop-free equilibrium $(0, 0, V^*, 0)$ is unstable in $\Omega$.
* *Equivalent threshold.* Define
  $J_0 = \beta_{pv}\beta_{vp}P^*V^*/(((m_i - m_h)P^* + \gamma)\alpha_v(0))$
  when the denominator is nonzero and set $J_0 = 0$ otherwise, as in Lean. Then
  $R_0 = 1 \iff H_0 = 1 - V_0 \iff J_0 = 1$; and when $(m_i - m_h)P^* + \gamma > 0$,
  $R_0 < 1 \iff J_0 < 1$, which is the condition that the reduced $2 \times 2$ Jacobian of the
  infected subsystem at $E_{DFE}$ has positive determinant.

The roguing rate may vanish ($\gamma \ge 0$), as Table 1 and Remark 3.1 of the source allow.

Source: M. Chapwanya and Y. Dumont, "Application of Mathematical Epidemiology to crop vector-borne
diseases. The cassava mosaic virus disease case", arXiv:1912.05370v1 (2019), Section 3:
Theorem 3.1, Section 3.1 (eq. (5), Remark 3.1, Theorem 3.2), Section 3.2 (eq. (8),
Proposition 3.1) and Remark 3.4. -/
theorem_wanted cropWhiteflyMosaic_threshold (P : Params) (hP : P.Admissible) :
    ((∀ x₀ ∈ P.Omega, ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧
        IsIntegralCurveOn x (fun _ ↦ P.field) (Ici 0)) ∧
      (∀ x y : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ ↦ P.field) (Ici 0) →
        IsIntegralCurveOn y (fun _ ↦ P.field) (Ici 0) → x 0 ∈ P.Omega → x 0 = y 0 →
          EqOn x y (Ici 0)) ∧
      ∀ x : ℝ → Fin 4 → ℝ, IsIntegralCurveOn x (fun _ ↦ P.field) (Ici 0) → x 0 ∈ P.Omega →
        ∀ t, 0 ≤ t → x t ∈ P.Omega) ∧
    P.field P.vectorFree = 0 ∧ P.IsUnstable P.vectorFree ∧
    (P.kp < P.rp P.Vstar →
      P.field P.diseaseFree = 0 ∧ P.R0 = P.R0Formula ∧
      (P.R0 < 1 → P.IsLocallyAsymptoticallyStable P.diseaseFree) ∧
      (1 < P.R0 → P.IsUnstable P.diseaseFree) ∧
      (P.γ = 0 → P.mi = P.mh → P.V0 = 1 ∧ 1 < P.R0) ∧
      P.field P.cropFree = 0 ∧ P.IsUnstable P.cropFree ∧
      (P.R0 = 1 ↔ P.H0 = 1 - P.V0) ∧ (P.H0 = 1 - P.V0 ↔ P.J0 = 1) ∧
      (0 < P.extraRemoval →
        (P.R0 < 1 ↔ P.J0 < 1) ∧ (0 < P.reducedJacobian.det ↔ P.J0 < 1)))

end

end WantedExt.Biology.Epidemiology.CropWhiteflyMosaicR0Wanted
