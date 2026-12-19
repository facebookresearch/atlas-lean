/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Repressilator
public import MathlibExt.Algebra.Polynomial.CubicHopfAffine
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equilibria and Hopf bifurcations of an SIR model with an incidence-driven vaccination game

Della Marca, d'Onofrio, Sensi and Sottile couple an SIR model with births and deaths at rate `μ`
to an imitation game for the fraction `p` of newborns who are vaccinated. With susceptible and
infectious fractions `S`, `I`, transmission rate `β`, recovery rate `ν`, switching rate `k`,
normalised net payoff of vaccinating `δ`, weight `θ` of the incidence information `β S I` and
public-health push `γ`, the model is (source system (6))

  `S' = μ (1 - p) - μ S - β S I`,   `I' = β S I - (ν + μ) I`,
  `p' = k (p (1 - p) (δ + θ β S I - p) + γ (1 - p))`.

`vectorField P` is this right-hand side on states `x : Fin 3 → ℝ` with `x 0 = S`, `x 1 = I` and
`x 2 = p`. Put `𝓡₀ = β / (ν + μ)` (`R0`), `p_c = 1 - 1/𝓡₀` (`criticalCoverage`),
`γ̄ = 1 - δ` (`pushThreshold`) and `γ_c = p_c (p_c - δ)` (`criticalPush`).

**Stability.** An equilibrium is linearly stable (`IsLinearlyStable`) when every eigenvalue of the
linearization there has negative real part, and linearly unstable (`IsLinearlyUnstable`) when some
eigenvalue has positive real part. At a linearly stable equilibrium every solution defined on
`[0, ∞)` that starts close enough to it converges to it exponentially, by Lyapunov's indirect
method (`IsLinearlyStable.exists_decay`).

**Equilibria** (`equilibria`, for admissible parameters with `𝓡₀ > 1`). `E^P = (0, 0, 1)` is an
equilibrium, linearly stable for `γ > γ̄` and linearly unstable for `γ < γ̄`. The disease-free
state `E⁰ = (1 - p⁰, 0, p⁰)`, `p⁰ = (δ + √(δ² + 4γ)) / 2`, is an equilibrium with `p⁰ < 1` exactly
when `γ < γ̄`; `γ_c < γ̄` when `δ < 1`; `γ > γ_c` iff `p⁰ > p_c`; and `E⁰` is linearly stable for
`γ_c < γ < γ̄` and linearly unstable for `γ < γ_c`. The endemic state `E* = (1/𝓡₀, I*, p*)` of
source formula (9) is an equilibrium; `I* > 0` iff `γ < γ_c`, and then `0 < p* < 1`; every
equilibrium with `I > 0` and `p > 0` is `E*`; and `E* = E⁰` at `γ = γ_c`.

**Stability of `E*`** (`endemic_stability`, for `𝓡₀ > 1` and `γ < γ_c`). With `q₁`, `q₂`, `q₃`
and `W` of source (10) and Theorem 2 (`q1`, `q2`, `q3`, `hopfIndex`), the eigenvalues of the
linearization at `E*` are the roots of `λ³ + a₁ λ² + a₂ λ + a₃` (`charA1`, `charA2`, `charA3`),
and `E*` is linearly stable iff `a₃ < a₁ a₂`. If `W > 0` it is linearly stable for every switching
rate `k > 0`; if `W = 0` it is linearly stable for every `k > 0` except one rate `k₀ > 0`, at
which `a₃ = a₁ a₂`.

**Hopf bifurcation** (`hopf_bifurcation`, for `W < 0`). There are rates `0 < k₁ < k₂` such that
`E*` is linearly stable for `0 < k < k₁` and `k > k₂` and linearly unstable for `k₁ < k < k₂`. At
`k = k₁` and `k = k₂` the eigenvalues are `-a₁ < 0` and a simple pure imaginary pair `±iω`,
`ω = √a₂`, and an eigenvalue curve through `iω` crosses the imaginary axis with nonzero speed as
`k` varies (`MathlibExt.CubicHopf.exists_root_curve_affine`). The classical local Hopf theorem,
taken as the hypothesis `HopfBifurcationTheorem 3`, then gives nonconstant periodic solutions
near `E*`, with periods near `2π / ω`, for switching rates near `kᵢ`.

The source's global attractivity statements for `E^P` and `E⁰` (Appendix A.1, A.2), its
oscillations in the sense of Yakubovich and its geometric singular perturbation analysis for
large `k` (Section 5) are not formalized here.

## Main results

* `equilibria`: the three equilibria, their thresholds and their linear stability.
* `endemic_stability`: the Routh–Hurwitz criterion at `E*`, stable for `W > 0` and for `W = 0`
  except at one switching rate.
* `hopf_bifurcation`: the stability switches at `k₁ < k₂`, the Hopf eigenvalue conditions and,
  assuming `HopfBifurcationTheorem 3`, the periodic solutions near `E*`.
* `IsLinearlyStable.exists_decay`: exponential convergence near a linearly stable equilibrium.

## References

* R. Della Marca, A. d'Onofrio, M. Sensi and S. Sottile, *A geometric analysis of the impact of
  large but finite switching rates on vaccination evolutionary games*, Nonlinear Analysis: Real
  World Applications 75 (2024), 103986; preprint arXiv:2303.14248v1 (2023), Section 2 (system (6),
  Eq. (1)), Section 3 (Eqs. (7)–(10), Theorem 2) and Appendix A.1–A.2.
* E. Hopf (1942) and J. E. Marsden and M. McCracken, *The Hopf Bifurcation and Its Applications*,
  Springer (1976) (the Hopf theorem stated as `HopfBifurcationTheorem`).
-/

@[expose] public noncomputable section

open Filter Polynomial Real Set
open scoped Topology ContDiff

namespace Domains.Biology.Epidemiology.IncidenceDrivenVaccinationGame

open MathlibExt.Biology.Dynamics.Repressilator (linCharpoly HopfBifurcationTheorem)

/-! ### The model -/

/-- **Parameters of the incidence-driven vaccination game.** `μ` is the birth and death rate, `β`
the transmission rate, `ν` the recovery rate, `k` the switching rate of vaccination opinions, `δ`
the normalised net payoff of vaccinating, `θ` the weight of the incidence information and `γ` the
public-health push towards vaccination.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 2 (system
(6) and the rescaling (4)). -/
structure Params where
  μ : ℝ  -- the birth and death rate
  β : ℝ  -- the transmission rate
  ν : ℝ  -- the recovery rate
  k : ℝ  -- the switching rate
  δ : ℝ  -- the normalised net payoff of vaccinating
  θ : ℝ  -- the weight of the incidence information
  γ : ℝ  -- the public-health push

/-- **Admissible parameters of the incidence-driven vaccination game.** `μ, β, k, θ > 0` and
`ν, δ, γ ≥ 0`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 2 (system
(6); `δ ≥ 0` from `θ₀ ≥ α₀` in (2) and the rescaling (4)). -/
structure Params.Admissible (P : Params) : Prop where
  μ_pos : 0 < P.μ
  β_pos : 0 < P.β
  ν_nonneg : 0 ≤ P.ν
  k_pos : 0 < P.k
  δ_nonneg : 0 ≤ P.δ
  θ_pos : 0 < P.θ
  γ_nonneg : 0 ≤ P.γ

/-- **Vector field of the incidence-driven vaccination game.** At the state `x` with `x 0 = S`,
`x 1 = I` and `x 2 = p`, the right-hand side has the components `μ (1 - p) - μ S - β S I`,
`β S I - (ν + μ) I` and `k (p (1 - p) (δ + θ β S I - p) + γ (1 - p))`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 2,
system (6). -/
def vectorField (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.μ * (1 - x 2) - P.μ * x 0 - P.β * x 0 * x 1,
    P.β * x 0 * x 1 - (P.ν + P.μ) * x 1,
    P.k * (x 2 * (1 - x 2) * (P.δ + P.θ * P.β * x 0 * x 1 - x 2) + P.γ * (1 - x 2))]

/-- **Basic reproduction number.** `𝓡₀ = β / (ν + μ)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 2, Eq. (1). -/
def R0 (P : Params) : ℝ := P.β / (P.ν + P.μ)

/-- **Critical vaccine coverage.** `p_c = 1 - 1/𝓡₀`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3 (the
definition of `p_c` after Eq. (8)). -/
def criticalCoverage (P : Params) : ℝ := 1 - 1 / R0 P

/-- **Push threshold for full vaccination.** `γ̄ = 1 - δ`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3 (the
threshold `γ̄` for `E^P`). -/
def pushThreshold (P : Params) : ℝ := 1 - P.δ

/-- **Critical public-health push.** `γ_c = p_c (p_c - δ)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (8). -/
def criticalPush (P : Params) : ℝ := criticalCoverage P * (criticalCoverage P - P.δ)

/-- **Vaccine uptake at the disease-free equilibrium.** `p⁰ = (δ + √(δ² + 4γ)) / 2`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (7). -/
def diseaseFreeUptake (P : Params) : ℝ := (P.δ + √(P.δ ^ 2 + 4 * P.γ)) / 2

/-- **Vaccine uptake at the endemic equilibrium.** With `b = δ + θ μ p_c`,
`p* = (b + √(b² + 4 γ (1 + θ μ))) / (2 (1 + θ μ))`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (9). -/
def endemicUptake (P : Params) : ℝ :=
  (P.δ + P.θ * P.μ * criticalCoverage P +
      √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ))) /
    (2 * (1 + P.θ * P.μ))

/-- **Full-vaccination equilibrium.** `E^P = (0, 0, 1)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3 (the
equilibrium `E^P`). -/
def vaccinatedEquilibrium : Fin 3 → ℝ := ![0, 0, 1]

/-- **Disease-free equilibrium with partial vaccination.** `E⁰ = (1 - p⁰, 0, p⁰)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3 (the
equilibrium `E⁰` with `p⁰` of Eq. (7)). -/
def diseaseFreeEquilibrium (P : Params) : Fin 3 → ℝ :=
  ![1 - diseaseFreeUptake P, 0, diseaseFreeUptake P]

/-- **Endemic equilibrium.** `E* = (1/𝓡₀, μ (p_c - p*) / (ν + μ), p*)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (9). -/
def endemicEquilibrium (P : Params) : Fin 3 → ℝ :=
  ![1 / R0 P, P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P), endemicUptake P]

/-- **The quantity `q₁`.** `q₁ = μ + β I*`, with `I*` the infectious component of `E*`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (10). -/
def q1 (P : Params) : ℝ := P.μ + P.β * endemicEquilibrium P 1

/-- **The quantity `q₂`.** `q₂ = (ν + μ) β I*`, with `I*` the infectious component of `E*`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (10). -/
def q2 (P : Params) : ℝ := (P.ν + P.μ) * P.β * endemicEquilibrium P 1

/-- **The quantity `q₃`.** `q₃ = γ / p* + p*`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (10). -/
def q3 (P : Params) : ℝ := P.γ / endemicUptake P + endemicUptake P

/-- **The Hopf index `W`.** With `I*`, `p*` the components of `E*`,
`W = q₁² q₃ + θ μ p* β I* (β I* - ν) + 2 √(q₁ q₂ q₃ (q₁ q₃ + θ μ p* β I*))`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Theorem 2. -/
def hopfIndex (P : Params) : ℝ :=
  q1 P ^ 2 * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1) *
      (P.β * endemicEquilibrium P 1 - P.ν) +
    2 * √(q1 P * q2 P * q3 P *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)))

/-- **Coefficient `a₁` of the characteristic polynomial at `E*`.** `a₁ = k (1 - p*) q₃ + q₁`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2. -/
def charA1 (P : Params) : ℝ := P.k * (1 - endemicUptake P) * q3 P + q1 P

/-- **Coefficient `a₂` of the characteristic polynomial at `E*`.**
`a₂ = k (1 - p*) (q₁ q₃ + θ μ p* β I*) + q₂`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2. -/
def charA2 (P : Params) : ℝ :=
  P.k * (1 - endemicUptake P) *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) + q2 P

/-- **Coefficient `a₃` of the characteristic polynomial at `E*`.**
`a₃ = k (1 - p*) q₂ (q₃ + θ μ p*)`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2. -/
def charA3 (P : Params) : ℝ :=
  P.k * (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P)

/-- **Jacobian matrix of the incidence-driven vaccination game.** At the state `x = (S, I, p)`,
the matrix with rows `(-μ - β I, -β S, -μ)`, `(β I, β S - (ν + μ), 0)` and
`(k p (1 - p) θ β I, k p (1 - p) θ β S, k ((1 - 2p) (δ + θ β S I - p) - p (1 - p) - γ))`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2 (the Jacobian matrix of system (6)). -/
def jacobian (P : Params) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-P.μ - P.β * x 1, -(P.β * x 0), -P.μ;
    P.β * x 1, P.β * x 0 - (P.ν + P.μ), 0;
    P.k * (x 2 * (1 - x 2) * (P.θ * P.β * x 1)), P.k * (x 2 * (1 - x 2) * (P.θ * P.β * x 0)),
      P.k * ((1 - 2 * x 2) * (P.δ + P.θ * P.β * x 0 * x 1 - x 2) - x 2 * (1 - x 2) - P.γ)]

/-- **Linear stability of a state of the incidence-driven vaccination game.** Every eigenvalue of
the linearization of `vectorField P` at `x`, that is every complex root of
`linCharpoly (vectorField P) x`, has negative real part.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2 (local asymptotic stability by the Routh–Hurwitz criterion). -/
def IsLinearlyStable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∀ z : ℂ, (linCharpoly (vectorField P) x).IsRoot z → z.re < 0

/-- **Linear instability of a state of the incidence-driven vaccination game.** Some eigenvalue of
the linearization of `vectorField P` at `x`, a complex root of `linCharpoly (vectorField P) x`,
has positive real part.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3 and
Appendix A.1–A.2 (instability by linearization). -/
def IsLinearlyUnstable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ z : ℂ, (linCharpoly (vectorField P) x).IsRoot z ∧ 0 < z.re

/-! ### The linearization -/

-- The derivative of `vectorField P` at every state.
private theorem hasFDerivAt_vectorField (P : Params) (x : Fin 3 → ℝ) :
    HasFDerivAt (vectorField P) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian P x)))
      x := by
  have hπ : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := ((((hπ 2).const_sub 1).const_mul P.μ).fun_sub ((hπ 0).const_mul P.μ)).fun_sub
      (((hπ 0).const_mul P.β).fun_mul (hπ 1))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have h := (((hπ 0).const_mul P.β).fun_mul (hπ 1)).fun_sub ((hπ 1).const_mul (P.ν + P.μ))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · have h := ((((hπ 2).fun_mul ((hπ 2).const_sub 1)).fun_mul
      (((((hπ 0).const_mul (P.θ * P.β)).fun_mul (hπ 1)).const_add P.δ).fun_sub (hπ 2))).fun_add
      (((hπ 2).const_sub 1).const_mul P.γ)).const_mul P.k
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [vectorField]
    · ext v
      simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

private lemma linCharpoly_vectorField (P : Params) (x : Fin 3 → ℝ) :
    linCharpoly (vectorField P) x = (jacobian P x).charpoly.map Complex.ofRealHom := by
  rw [linCharpoly, (hasFDerivAt_vectorField P x).fderiv, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin']

-- The characteristic polynomial of a real `3 × 3` matrix.
private lemma charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
      C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 + M 1 1 * M 2 2 -
        M 1 2 * M 2 1) * X -
      C (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp
  ring

-- The linearization at a state whose matrix has a cubic with the given coefficients.
private lemma linCharpoly_eq_of (P : Params) (x : Fin 3 → ℝ) {c₁ c₂ c₃ : ℝ}
    (h₁ : jacobian P x 0 0 + jacobian P x 1 1 + jacobian P x 2 2 = -c₁)
    (h₂ : jacobian P x 0 0 * jacobian P x 1 1 - jacobian P x 0 1 * jacobian P x 1 0 +
      jacobian P x 0 0 * jacobian P x 2 2 - jacobian P x 0 2 * jacobian P x 2 0 +
      jacobian P x 1 1 * jacobian P x 2 2 - jacobian P x 1 2 * jacobian P x 2 1 = c₂)
    (h₃ : jacobian P x 0 0 * jacobian P x 1 1 * jacobian P x 2 2 -
      jacobian P x 0 0 * jacobian P x 1 2 * jacobian P x 2 1 -
      jacobian P x 0 1 * jacobian P x 1 0 * jacobian P x 2 2 +
      jacobian P x 0 1 * jacobian P x 1 2 * jacobian P x 2 0 +
      jacobian P x 0 2 * jacobian P x 1 0 * jacobian P x 2 1 -
      jacobian P x 0 2 * jacobian P x 1 1 * jacobian P x 2 0 = -c₃) :
    linCharpoly (vectorField P) x =
      X ^ 3 + C (c₁ : ℂ) * X ^ 2 + C (c₂ : ℂ) * X + C (c₃ : ℂ) := by
  rw [linCharpoly_vectorField, charpoly_fin_three, h₁, h₂, h₃]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_neg]
  simp only [C_neg]
  ring

-- Eigenvalues of a block-triangular `3 × 3` linearization.
private lemma isRoot_of_triangular (P : Params) (x : Fin 3 → ℝ) (h10 : jacobian P x 1 0 = 0)
    (h20 : jacobian P x 2 0 = 0) (h12 : jacobian P x 1 2 = 0) (z : ℂ) :
    (linCharpoly (vectorField P) x).IsRoot z ↔
      z = (jacobian P x 0 0 : ℂ) ∨ z = (jacobian P x 1 1 : ℂ) ∨ z = (jacobian P x 2 2 : ℂ) := by
  rw [linCharpoly_eq_of P x (c₁ := -(jacobian P x 0 0 + jacobian P x 1 1 + jacobian P x 2 2))
    (c₂ := jacobian P x 0 0 * jacobian P x 1 1 + jacobian P x 0 0 * jacobian P x 2 2 +
      jacobian P x 1 1 * jacobian P x 2 2)
    (c₃ := -(jacobian P x 0 0 * jacobian P x 1 1 * jacobian P x 2 2)) (by ring)
    (by rw [h10, h20, h12]; ring) (by rw [h10, h20, h12]; ring)]
  have e : ∀ w : ℂ,
      w ^ 3 + (-(jacobian P x 0 0 + jacobian P x 1 1 + jacobian P x 2 2) : ℝ) * w ^ 2 +
      ((jacobian P x 0 0 * jacobian P x 1 1 + jacobian P x 0 0 * jacobian P x 2 2 +
        jacobian P x 1 1 * jacobian P x 2 2 : ℝ) : ℂ) * w +
      ((-(jacobian P x 0 0 * jacobian P x 1 1 * jacobian P x 2 2) : ℝ) : ℂ) =
      (w - jacobian P x 0 0) * (w - jacobian P x 1 1) * (w - jacobian P x 2 2) := by
    intro w; push_cast; ring
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  rw [e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-! ### Algebraic facts -/

-- The admissibility hypotheses, unpacked for `positivity` and `linarith`.
private lemma Params.Admissible.facts {P : Params} (hP : P.Admissible) :
    0 < P.μ ∧ 0 < P.β ∧ 0 ≤ P.ν ∧ 0 < P.k ∧ 0 ≤ P.δ ∧ 0 < P.θ ∧ 0 ≤ P.γ :=
  ⟨hP.μ_pos, hP.β_pos, hP.ν_nonneg, hP.k_pos, hP.δ_nonneg, hP.θ_pos, hP.γ_nonneg⟩

private lemma nu_add_mu_pos {P : Params} (hP : P.Admissible) : 0 < P.ν + P.μ := by
  linarith [hP.μ_pos, hP.ν_nonneg]

private lemma beta_mul_inv_R0 {P : Params} (hP : P.Admissible) :
    P.β * (1 / R0 P) = P.ν + P.μ := by
  have := nu_add_mu_pos hP
  have := hP.β_pos
  unfold R0
  field_simp

private lemma criticalCoverage_pos {P : Params} (hR : 1 < R0 P) :
    0 < criticalCoverage P := by
  unfold criticalCoverage
  have : 1 / R0 P < 1 := by rw [div_lt_one (by linarith)]; exact hR
  linarith

private lemma criticalCoverage_lt_one {P : Params} (hR : 1 < R0 P) : criticalCoverage P < 1 := by
  unfold criticalCoverage
  have : 0 < 1 / R0 P := by positivity
  linarith

-- `p⁰` solves `x² - δ x - γ = 0`, and the quadratic factors through `p⁰` and a root `≤ 0`.
private lemma diseaseFreeUptake_facts {P : Params} (hP : P.Admissible) :
    0 ≤ diseaseFreeUptake P ∧ (P.δ - √(P.δ ^ 2 + 4 * P.γ)) / 2 ≤ 0 ∧
      P.δ - 2 * diseaseFreeUptake P = -√(P.δ ^ 2 + 4 * P.γ) ∧
      ∀ x : ℝ, x ^ 2 - P.δ * x - P.γ =
        (x - diseaseFreeUptake P) * (x - (P.δ - √(P.δ ^ 2 + 4 * P.γ)) / 2) := by
  obtain ⟨-, -, -, -, hδ, -, hγ⟩ := hP.facts
  have hs0 : 0 ≤ √(P.δ ^ 2 + 4 * P.γ) := Real.sqrt_nonneg _
  have hs2 : √(P.δ ^ 2 + 4 * P.γ) ^ 2 = P.δ ^ 2 + 4 * P.γ := Real.sq_sqrt (by positivity)
  have hsδ : P.δ ≤ √(P.δ ^ 2 + 4 * P.γ) := by nlinarith
  refine ⟨by unfold diseaseFreeUptake; positivity, by linarith, ?_, fun x => ?_⟩
  · unfold diseaseFreeUptake; ring
  · unfold diseaseFreeUptake; linear_combination (1 / 4 : ℝ) * hs2

-- `p*` solves `(1 + θ μ) x² - (δ + θ μ p_c) x - γ = 0`; the quadratic factors through `p*` and a
-- root `≤ 0`.
private lemma endemicUptake_facts {P : Params} (hP : P.Admissible) (hR : 1 < R0 P) :
    0 < endemicUptake P ∧
      (∀ x : ℝ, (1 + P.θ * P.μ) * x ^ 2 - (P.δ + P.θ * P.μ * criticalCoverage P) * x - P.γ =
        (1 + P.θ * P.μ) * (x - endemicUptake P) *
          (x - (P.δ + P.θ * P.μ * criticalCoverage P -
            √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ))) /
            (2 * (1 + P.θ * P.μ)))) ∧
      (P.δ + P.θ * P.μ * criticalCoverage P -
          √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ))) /
        (2 * (1 + P.θ * P.μ)) ≤ 0 := by
  obtain ⟨hμ, -, -, -, hδ, hθ, hγ⟩ := hP.facts
  have hpc := criticalCoverage_pos hR
  have hb : 0 < P.δ + P.θ * P.μ * criticalCoverage P := by positivity
  have ha : 0 < 1 + P.θ * P.μ := by positivity
  have hs0 : 0 ≤ √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ)) :=
    Real.sqrt_nonneg _
  have hs2 : √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ)) ^ 2 =
      (P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ) :=
    Real.sq_sqrt (by positivity)
  have hsb : P.δ + P.θ * P.μ * criticalCoverage P ≤
      √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ)) := by nlinarith
  refine ⟨by unfold endemicUptake; positivity, fun x => ?_, ?_⟩
  · unfold endemicUptake
    generalize √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ)) = s
      at hs2 ⊢
    field_simp
    linear_combination hs2
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma endemicUptake_rel {P : Params} (hP : P.Admissible) (hR : 1 < R0 P) :
    (1 + P.θ * P.μ) * endemicUptake P ^ 2 -
      (P.δ + P.θ * P.μ * criticalCoverage P) * endemicUptake P - P.γ = 0 := by
  rw [(endemicUptake_facts hP hR).2.1]
  ring

-- The infectious component of `E*` is positive iff `γ < γ_c`, i.e. iff `p* < p_c`.
private lemma endemicUptake_lt_iff {P : Params} (hP : P.Admissible) (hR : 1 < R0 P) :
    endemicUptake P < criticalCoverage P ↔ P.γ < criticalPush P := by
  obtain ⟨-, hfac, hm⟩ := endemicUptake_facts hP hR
  have hpc := criticalCoverage_pos hR
  have ha : 0 < 1 + P.θ * P.μ := by have := hP.θ_pos; have := hP.μ_pos; positivity
  have e := hfac (criticalCoverage P)
  have hQ : (1 + P.θ * P.μ) * criticalCoverage P ^ 2 -
      (P.δ + P.θ * P.μ * criticalCoverage P) * criticalCoverage P - P.γ =
      criticalPush P - P.γ := by unfold criticalPush; ring
  rw [hQ] at e
  set m := (P.δ + P.θ * P.μ * criticalCoverage P -
    √((P.δ + P.θ * P.μ * criticalCoverage P) ^ 2 + 4 * P.γ * (1 + P.θ * P.μ))) /
      (2 * (1 + P.θ * P.μ))
  have hcm : 0 < criticalCoverage P - m := by linarith
  constructor
  · intro h
    have : 0 < (1 + P.θ * P.μ) * (criticalCoverage P - endemicUptake P) *
        (criticalCoverage P - m) := by
      have := sub_pos.2 h
      positivity
    linarith
  · intro h
    by_contra hc
    push Not at hc
    have : (1 + P.θ * P.μ) * (criticalCoverage P - endemicUptake P) *
        (criticalCoverage P - m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)) hcm.le
    linarith

private lemma diseaseFreeUptake_iff {P : Params} (hP : P.Admissible) (hR : 1 < R0 P) :
    (criticalPush P < P.γ ↔ criticalCoverage P < diseaseFreeUptake P) ∧
      (P.γ < criticalPush P ↔ diseaseFreeUptake P < criticalCoverage P) := by
  obtain ⟨-, hm, -, hfac⟩ := diseaseFreeUptake_facts hP
  have hpc := criticalCoverage_pos hR
  have e := hfac (criticalCoverage P)
  have hQ : criticalCoverage P ^ 2 - P.δ * criticalCoverage P - P.γ =
      criticalPush P - P.γ := by unfold criticalPush; ring
  rw [hQ] at e
  set m := (P.δ - √(P.δ ^ 2 + 4 * P.γ)) / 2
  have hcm : 0 < criticalCoverage P - m := by linarith
  constructor
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have : 0 ≤ (criticalCoverage P - diseaseFreeUptake P) * (criticalCoverage P - m) :=
        mul_nonneg (by linarith) hcm.le
      linarith
    · intro h
      have : (criticalCoverage P - diseaseFreeUptake P) * (criticalCoverage P - m) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hcm
      linarith
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have : (criticalCoverage P - diseaseFreeUptake P) * (criticalCoverage P - m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hcm.le
      linarith
    · intro h
      have : 0 < (criticalCoverage P - diseaseFreeUptake P) * (criticalCoverage P - m) :=
        mul_pos (by linarith) hcm
      linarith

private lemma diseaseFreeUptake_lt_one_iff {P : Params} (hP : P.Admissible) :
    diseaseFreeUptake P < 1 ↔ P.γ < pushThreshold P := by
  obtain ⟨-, -, -, -, hδ, -, hγ⟩ := hP.facts
  have hs0 : 0 ≤ √(P.δ ^ 2 + 4 * P.γ) := Real.sqrt_nonneg _
  have hs2 : √(P.δ ^ 2 + 4 * P.γ) ^ 2 = P.δ ^ 2 + 4 * P.γ := Real.sq_sqrt (by positivity)
  unfold diseaseFreeUptake pushThreshold
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ### Equilibria -/

private lemma vectorField_vaccinated (P : Params) : vectorField P vaccinatedEquilibrium = 0 := by
  funext i
  fin_cases i <;> simp [vectorField, vaccinatedEquilibrium]

private lemma vectorField_diseaseFree {P : Params} (hP : P.Admissible) :
    vectorField P (diseaseFreeEquilibrium P) = 0 := by
  obtain ⟨-, -, -, hfac⟩ := diseaseFreeUptake_facts hP
  have e := hfac (diseaseFreeUptake P)
  funext i
  fin_cases i
  · simp [vectorField, diseaseFreeEquilibrium]
  · simp [vectorField, diseaseFreeEquilibrium]
  · simp [vectorField, diseaseFreeEquilibrium, -mul_eq_zero]
    linear_combination (-P.k * (1 - diseaseFreeUptake P)) * e

private lemma beta_mul_endemic {P : Params} (hP : P.Admissible) :
    P.β * (1 / R0 P) * (P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P)) =
      P.μ * (criticalCoverage P - endemicUptake P) := by
  rw [beta_mul_inv_R0 hP]
  have := nu_add_mu_pos hP
  field_simp

private lemma vectorField_endemic {P : Params} (hP : P.Admissible) (hR : 1 < R0 P) :
    vectorField P (endemicEquilibrium P) = 0 := by
  have hSI := beta_mul_endemic hP
  have hS := beta_mul_inv_R0 hP
  have hrel := endemicUptake_rel hP hR
  have hpc : criticalCoverage P = 1 - 1 / R0 P := rfl
  funext i
  fin_cases i
  · simp only [vectorField, endemicEquilibrium]
    simp
    linear_combination (-1 : ℝ) * hSI - P.μ * hpc
  · simp only [vectorField, endemicEquilibrium]
    simp
    linear_combination (P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P)) * hS
  · simp only [vectorField, endemicEquilibrium]
    simp [-mul_eq_zero]
    linear_combination (P.k * endemicUptake P * (1 - endemicUptake P) * P.θ) * hSI -
      (P.k * (1 - endemicUptake P)) * hrel

private lemma eq_endemic_of_eq_zero {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    {x : Fin 3 → ℝ} (hx : vectorField P x = 0) (h1 : 0 < x 1) (h2 : 0 < x 2) :
    x = endemicEquilibrium P := by
  obtain ⟨hμ, hβ, -, hk, -, hθ, -⟩ := hP.facts
  have hνμ := nu_add_mu_pos hP
  obtain ⟨-, hfac, hm⟩ := endemicUptake_facts hP hR
  have hpc1 := criticalCoverage_lt_one hR
  have e0 : P.μ * (1 - x 2) - P.μ * x 0 - P.β * x 0 * x 1 = 0 := by
    simpa [vectorField] using congrFun hx 0
  have e1 : P.β * x 0 * x 1 - (P.ν + P.μ) * x 1 = 0 := by
    simpa [vectorField] using congrFun hx 1
  have e2 : P.k * (x 2 * (1 - x 2) * (P.δ + P.θ * P.β * x 0 * x 1 - x 2) + P.γ * (1 - x 2)) = 0 :=
    congrFun hx 2
  have hx0 : P.β * x 0 = P.ν + P.μ := by
    have : x 1 * (P.β * x 0 - (P.ν + P.μ)) = 0 := by linear_combination e1
    linarith [(mul_eq_zero.1 this).resolve_left h1.ne']
  have hx0' : x 0 = 1 / R0 P := by
    unfold R0
    field_simp
    linarith
  have hpc : criticalCoverage P = 1 - 1 / R0 P := rfl
  have hx1' : x 1 = P.μ / (P.ν + P.μ) * (criticalCoverage P - x 2) := by
    field_simp
    rw [hpc, ← hx0']
    linear_combination -e0 - x 1 * hx0
  have hne : x 2 ≠ 1 := by
    intro h
    rw [h] at hx1'
    have : P.μ / (P.ν + P.μ) * (criticalCoverage P - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have hθI : P.θ * P.β * x 0 * x 1 = P.θ * P.μ * (criticalCoverage P - x 2) := by
    rw [hx1', mul_assoc P.θ, hx0]
    field_simp
  have hq : (1 + P.θ * P.μ) * x 2 ^ 2 - (P.δ + P.θ * P.μ * criticalCoverage P) * x 2 - P.γ =
      0 := by
    have hk1 : P.k * (1 - x 2) ≠ 0 := mul_ne_zero hk.ne' (sub_ne_zero.2 (Ne.symm hne))
    have : P.k * (1 - x 2) *
        ((1 + P.θ * P.μ) * x 2 ^ 2 - (P.δ + P.θ * P.μ * criticalCoverage P) * x 2 - P.γ) = 0 := by
      linear_combination -e2 + (P.k * x 2 * (1 - x 2)) * hθI
    exact (mul_eq_zero.1 this).resolve_left hk1
  rw [hfac] at hq
  have ha : 0 < 1 + P.θ * P.μ := by positivity
  have hx2 : x 2 = endemicUptake P := by
    rcases mul_eq_zero.1 hq with h | h
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha.ne')
    · linarith [sub_eq_zero.1 h]
  funext i
  fin_cases i
  · simpa [endemicEquilibrium] using hx0'
  · simpa [endemicEquilibrium, hx2] using hx1'
  · simpa [endemicEquilibrium] using hx2

private lemma endemic_eq_diseaseFree {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ = criticalPush P) : endemicEquilibrium P = diseaseFreeEquilibrium P := by
  have h1 : ¬ endemicUptake P < criticalCoverage P := fun h =>
    lt_irrefl _ (hγ ▸ (endemicUptake_lt_iff hP hR).1 h)
  have hpc := criticalCoverage_pos hR
  obtain ⟨-, hfac, hm⟩ := endemicUptake_facts hP hR
  have e := hfac (criticalCoverage P)
  have hQ : (1 + P.θ * P.μ) * criticalCoverage P ^ 2 -
      (P.δ + P.θ * P.μ * criticalCoverage P) * criticalCoverage P - P.γ = 0 := by
    rw [hγ]; unfold criticalPush; ring
  rw [hQ] at e
  have ha : 0 < 1 + P.θ * P.μ := by have := hP.θ_pos; have := hP.μ_pos; positivity
  have hps : endemicUptake P = criticalCoverage P := by
    rcases mul_eq_zero.1 e.symm with h | h
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha.ne')).symm
    · linarith [sub_eq_zero.1 h]
  obtain ⟨-, hm0, -, hfac0⟩ := diseaseFreeUptake_facts hP
  have e0 := hfac0 (criticalCoverage P)
  have hQ0 : criticalCoverage P ^ 2 - P.δ * criticalCoverage P - P.γ = 0 := by
    rw [hγ]; unfold criticalPush; ring
  rw [hQ0] at e0
  have hp0 : diseaseFreeUptake P = criticalCoverage P := by
    rcases mul_eq_zero.1 e0.symm with h | h
    · exact (sub_eq_zero.1 h).symm
    · linarith [sub_eq_zero.1 h]
  have hpc' : criticalCoverage P = 1 - 1 / R0 P := rfl
  funext i
  fin_cases i
  · change 1 / R0 P = 1 - diseaseFreeUptake P
    rw [hp0, hpc']
    ring
  · simp [endemicEquilibrium, diseaseFreeEquilibrium, hps]
  · simp [endemicEquilibrium, diseaseFreeEquilibrium, hps, hp0]

/-! ### Linear stability of the disease-free equilibria -/

private lemma isRoot_vaccinated (P : Params) (z : ℂ) :
    (linCharpoly (vectorField P) vaccinatedEquilibrium).IsRoot z ↔
      z = ((-P.μ : ℝ) : ℂ) ∨ z = ((-(P.ν + P.μ) : ℝ) : ℂ) ∨
        z = ((P.k * (pushThreshold P - P.γ) : ℝ) : ℂ) := by
  have h := isRoot_of_triangular P vaccinatedEquilibrium
    (by simp [jacobian, vaccinatedEquilibrium]) (by simp [jacobian, vaccinatedEquilibrium])
    (by simp [jacobian]) z
  have e0 : jacobian P vaccinatedEquilibrium 0 0 = -P.μ := by
    simp [jacobian, vaccinatedEquilibrium]
  have e1 : jacobian P vaccinatedEquilibrium 1 1 = -(P.ν + P.μ) := by
    simp [jacobian, vaccinatedEquilibrium]
  have e2 : jacobian P vaccinatedEquilibrium 2 2 = P.k * (pushThreshold P - P.γ) := by
    change P.k * ((1 - 2 * 1) * (P.δ + P.θ * P.β * 0 * 0 - 1) - 1 * (1 - 1) - P.γ) = _
    unfold pushThreshold
    ring
  rw [h, e0, e1, e2]

private lemma isRoot_diseaseFree {P : Params} (hP : P.Admissible) (z : ℂ) :
    (linCharpoly (vectorField P) (diseaseFreeEquilibrium P)).IsRoot z ↔
      z = ((-P.μ : ℝ) : ℂ) ∨ z = ((P.β * (1 - diseaseFreeUptake P) - (P.ν + P.μ) : ℝ) : ℂ) ∨
        z = ((-(P.k * (1 - diseaseFreeUptake P) * √(P.δ ^ 2 + 4 * P.γ)) : ℝ) : ℂ) := by
  obtain ⟨-, -, hds, hfac⟩ := diseaseFreeUptake_facts hP
  have hrel : diseaseFreeUptake P ^ 2 - P.δ * diseaseFreeUptake P - P.γ = 0 := by
    rw [hfac]; ring
  have h := isRoot_of_triangular P (diseaseFreeEquilibrium P)
    (by simp [jacobian, diseaseFreeEquilibrium]) (by simp [jacobian, diseaseFreeEquilibrium])
    (by simp [jacobian]) z
  have e0 : jacobian P (diseaseFreeEquilibrium P) 0 0 = -P.μ := by
    simp [jacobian, diseaseFreeEquilibrium]
  have e1 : jacobian P (diseaseFreeEquilibrium P) 1 1 =
      P.β * (1 - diseaseFreeUptake P) - (P.ν + P.μ) := by
    simp [jacobian, diseaseFreeEquilibrium]
  have e2 : jacobian P (diseaseFreeEquilibrium P) 2 2 =
      -(P.k * (1 - diseaseFreeUptake P) * √(P.δ ^ 2 + 4 * P.γ)) := by
    simp [jacobian, diseaseFreeEquilibrium]
    linear_combination P.k * hrel + (P.k * (1 - diseaseFreeUptake P)) * hds
  rw [h, e0, e1, e2]

/-! ### The linearization at the endemic equilibrium -/

-- Positivity at the endemic equilibrium for `γ < γ_c`.
private lemma endemic_pos {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) :
    0 < endemicEquilibrium P 1 ∧ 0 < endemicUptake P ∧ endemicUptake P < 1 ∧ 0 < q1 P ∧
      0 < q2 P ∧ 0 < q3 P := by
  obtain ⟨hμ, hβ, -, -, -, -, hγ0⟩ := hP.facts
  have hνμ := nu_add_mu_pos hP
  have hlt := (endemicUptake_lt_iff hP hR).2 hγ
  have hp := (endemicUptake_facts hP hR).1
  have hpc1 := criticalCoverage_lt_one hR
  have hI : 0 < endemicEquilibrium P 1 := by
    change 0 < P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P)
    have := sub_pos.2 hlt
    positivity
  refine ⟨hI, hp, by linarith, ?_, ?_, ?_⟩
  · unfold q1; positivity
  · unfold q2; positivity
  · unfold q3; positivity

-- The entries of the Jacobian matrix at `E*`.
private lemma jacobian_endemic {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hp : endemicUptake P ≠ 0) :
    jacobian P (endemicEquilibrium P) 0 0 = -q1 P ∧
      jacobian P (endemicEquilibrium P) 0 1 = -(P.ν + P.μ) ∧
      jacobian P (endemicEquilibrium P) 0 2 = -P.μ ∧
      jacobian P (endemicEquilibrium P) 1 0 = P.β * endemicEquilibrium P 1 ∧
      jacobian P (endemicEquilibrium P) 1 1 = 0 ∧
      jacobian P (endemicEquilibrium P) 1 2 = 0 ∧
      jacobian P (endemicEquilibrium P) 2 0 = P.k * endemicUptake P * (1 - endemicUptake P) *
        P.θ * (P.β * endemicEquilibrium P 1) ∧
      jacobian P (endemicEquilibrium P) 2 1 = P.k * endemicUptake P * (1 - endemicUptake P) *
        P.θ * (P.ν + P.μ) ∧
      jacobian P (endemicEquilibrium P) 2 2 = -(P.k * (1 - endemicUptake P) * q3 P) := by
  have hS := beta_mul_inv_R0 hP
  have hSI := beta_mul_endemic hP
  have hrel := endemicUptake_rel hP hR
  refine ⟨?_, ?_, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · change -P.μ - P.β * endemicEquilibrium P 1 = -q1 P
    unfold q1
    ring
  · change -(P.β * (1 / R0 P)) = -(P.ν + P.μ)
    rw [hS]
  · change P.β * (1 / R0 P) - (P.ν + P.μ) = 0
    rw [hS]
    ring
  · change P.k * (endemicUptake P * (1 - endemicUptake P) * (P.θ * P.β * endemicEquilibrium P 1)) =
      _
    ring
  · change P.k * (endemicUptake P * (1 - endemicUptake P) * (P.θ * P.β * (1 / R0 P))) = _
    rw [mul_assoc P.θ, hS]
    ring
  · change P.k * ((1 - 2 * endemicUptake P) * (P.δ + P.θ * P.β * (1 / R0 P) *
      (P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P)) - endemicUptake P) -
        endemicUptake P * (1 - endemicUptake P) - P.γ) = _
    have hpJ : endemicUptake P * (P.k * ((1 - 2 * endemicUptake P) * (P.δ + P.θ * P.β *
        (1 / R0 P) * (P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P)) -
          endemicUptake P) - endemicUptake P * (1 - endemicUptake P) - P.γ)) =
        -(P.k * (1 - endemicUptake P) * (P.γ + endemicUptake P ^ 2)) := by
      linear_combination (P.k * endemicUptake P * (1 - 2 * endemicUptake P) * P.θ) * hSI +
        (P.k * (2 * endemicUptake P - 1)) * hrel
    unfold q3
    have e : -(P.k * (1 - endemicUptake P) * (P.γ / endemicUptake P + endemicUptake P)) *
        endemicUptake P = -(P.k * (1 - endemicUptake P) * (P.γ + endemicUptake P ^ 2)) := by
      field_simp
    apply mul_right_cancel₀ hp
    linear_combination hpJ - e

-- The characteristic polynomial of the linearization at `E*` is `λ³ + a₁ λ² + a₂ λ + a₃`.
private lemma linCharpoly_endemic {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hp : endemicUptake P ≠ 0) :
    linCharpoly (vectorField P) (endemicEquilibrium P) =
      X ^ 3 + C (charA1 P : ℂ) * X ^ 2 + C (charA2 P : ℂ) * X + C (charA3 P : ℂ) := by
  obtain ⟨j00, j01, j02, j10, j11, j12, j20, j21, j22⟩ := jacobian_endemic hP hR hp
  refine linCharpoly_eq_of P _ ?_ ?_ ?_
  · rw [j00, j11, j22]; unfold charA1; ring
  · rw [j00, j01, j02, j10, j11, j12, j20, j21, j22]; unfold charA2 q2; ring
  · rw [j00, j01, j02, j10, j11, j12, j20, j21, j22]; unfold charA3 q2; ring

private lemma isRoot_endemic_iff {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hp : endemicUptake P ≠ 0) (z : ℂ) :
    (linCharpoly (vectorField P) (endemicEquilibrium P)).IsRoot z ↔
      z ^ 3 + (charA1 P : ℂ) * z ^ 2 + (charA2 P : ℂ) * z + (charA3 P : ℂ) = 0 := by
  rw [linCharpoly_endemic hP hR hp]
  simp [IsRoot]

private lemma charA_pos {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) : 0 < charA1 P ∧ 0 < charA2 P ∧ 0 < charA3 P := by
  obtain ⟨hμ, hβ, -, hk, -, hθ, -⟩ := hP.facts
  obtain ⟨hI, hp, hp1, h1, h2, h3⟩ := endemic_pos hP hR hγ
  have h1p : 0 < 1 - endemicUptake P := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold charA1; positivity
  · unfold charA2; positivity
  · unfold charA3; positivity

private lemma isLinearlyStable_endemic_iff {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) :
    IsLinearlyStable P (endemicEquilibrium P) ↔ charA3 P < charA1 P * charA2 P := by
  obtain ⟨-, hp, -⟩ := endemic_pos hP hR hγ
  obtain ⟨h1, -, h3⟩ := charA_pos hP hR hγ
  have h := MetaMathlibExt.routhHurwitzCubic_iff (charA3 P) (charA2 P) (charA1 P)
  unfold IsLinearlyStable
  simp only [isRoot_endemic_iff hP hR hp.ne']
  rw [h]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨h1, h3, h'⟩⟩

private lemma isLinearlyUnstable_endemic {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) (hlt : charA1 P * charA2 P < charA3 P) :
    IsLinearlyUnstable P (endemicEquilibrium P) := by
  obtain ⟨-, hp, -⟩ := endemic_pos hP hR hγ
  obtain ⟨h1, h2, h3⟩ := charA_pos hP hR hγ
  obtain ⟨z, hz, hre⟩ := MathlibExt.CubicHopf.exists_root_re_pos h1.le h2.le h3 hlt
  exact ⟨z, (isRoot_endemic_iff hP hR hp.ne' z).2 hz, hre⟩

/-! ### The switching rate as a parameter -/

-- Changing the switching rate keeps the other parameters, hence admissibility.
private lemma Params.Admissible.with_k {P : Params} (hP : P.Admissible) {κ : ℝ} (hκ : 0 < κ) :
    ({ P with k := κ } : Params).Admissible :=
  ⟨hP.μ_pos, hP.β_pos, hP.ν_nonneg, hκ, hP.δ_nonneg, hP.θ_pos, hP.γ_nonneg⟩

-- The Routh–Hurwitz quantity `a₁ a₂ - a₃` as a quadratic `b₀ k² + b₁ k + b₂` in the switching rate.
private lemma routhHurwitz_quadratic (P : Params) (κ : ℝ) :
    charA1 { P with k := κ } * charA2 { P with k := κ } - charA3 { P with k := κ } =
      (1 - endemicUptake P) ^ 2 * q3 P *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) * κ ^ 2 +
        (1 - endemicUptake P) * (q1 P ^ 2 * q3 P + P.θ * P.μ * endemicUptake P *
          (P.β * endemicEquilibrium P 1) * (P.β * endemicEquilibrium P 1 - P.ν)) * κ +
        q1 P * q2 P := by
  change (κ * (1 - endemicUptake P) * q3 P + q1 P) * (κ * (1 - endemicUptake P) *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) + q2 P) -
    κ * (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) = _
  unfold q1 q2
  ring

-- `b₁ + 2 √(b₀ b₂) = (1 - p*) W`.
private lemma hopfIndex_eq {P : Params} (hp1 : endemicUptake P < 1) :
    (1 - endemicUptake P) * (q1 P ^ 2 * q3 P + P.θ * P.μ * endemicUptake P *
        (P.β * endemicEquilibrium P 1) * (P.β * endemicEquilibrium P 1 - P.ν)) +
      2 * √((1 - endemicUptake P) ^ 2 * q3 P *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) *
        (q1 P * q2 P)) =
      (1 - endemicUptake P) * hopfIndex P := by
  have e : (1 - endemicUptake P) ^ 2 * q3 P *
        (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) *
        (q1 P * q2 P) =
      (1 - endemicUptake P) ^ 2 * (q1 P * q2 P * q3 P *
        (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  unfold hopfIndex
  ring

-- The Hopf conditions at a root `κ > 0` of the Routh–Hurwitz quantity crossed with nonzero speed.
private lemma hopf_at {P : Params} (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) {κ : ℝ} (hκ : 0 < κ)
    (hcrit : charA3 { P with k := κ } = charA1 { P with k := κ } * charA2 { P with k := κ })
    (hs : (1 - endemicUptake P) * q3 P * charA2 { P with k := κ } +
      charA1 { P with k := κ } * ((1 - endemicUptake P) *
        (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) -
      (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) ≠ 0) :
    0 < charA2 { P with k := κ } ∧
      (∀ z : ℂ, (linCharpoly (vectorField { P with k := κ }) (endemicEquilibrium P)).IsRoot z ↔
        z = -(charA1 { P with k := κ } : ℂ) ∨ z = (√(charA2 { P with k := κ }) : ℂ) * Complex.I ∨
          z = -((√(charA2 { P with k := κ }) : ℂ) * Complex.I)) ∧
      (linCharpoly (vectorField { P with k := κ }) (endemicEquilibrium P)).rootMultiplicity
        ((√(charA2 { P with k := κ }) : ℂ) * Complex.I) = 1 ∧
      (∃ (lam : ℝ → ℂ) (lam' : ℂ),
        (∀ᶠ κ' in 𝓝 κ, (linCharpoly (vectorField { P with k := κ' })
          (endemicEquilibrium P)).IsRoot (lam κ')) ∧
        lam κ = (√(charA2 { P with k := κ }) : ℂ) * Complex.I ∧ HasDerivAt lam lam' κ ∧
        lam'.re ≠ 0) ∧
      (HopfBifurcationTheorem 3 → ∀ ε > 0, ∃ κ' T : ℝ, ∃ c : ℝ → Fin 3 → ℝ, |κ' - κ| < ε ∧
        0 < T ∧ |T - 2 * π / √(charA2 { P with k := κ })| < ε ∧
        IsIntegralCurve c (fun _ y => vectorField { P with k := κ' } y) ∧
        (∀ t, c (t + T) = c t) ∧ (∃ t, c t ≠ c 0) ∧
        ∀ t, dist (c t) (endemicEquilibrium P) < ε) := by
  have hPκ := hP.with_k hκ
  have hRκ : 1 < R0 { P with k := κ } := hR
  have hγκ : ({ P with k := κ } : Params).γ < criticalPush { P with k := κ } := hγ
  obtain ⟨-, hp, hp1, -⟩ := endemic_pos hP hR hγ
  obtain ⟨h1, h2, h3⟩ := charA_pos hPκ hRκ hγκ
  have hpoly : linCharpoly (vectorField { P with k := κ }) (endemicEquilibrium P) =
      X ^ 3 + C (charA1 { P with k := κ } : ℂ) * X ^ 2 + C (charA2 { P with k := κ } : ℂ) * X +
        C (charA3 { P with k := κ } : ℂ) := linCharpoly_endemic hPκ hRκ hp.ne'
  obtain ⟨hroots, hmult, himag⟩ := MathlibExt.CubicHopf.roots_of_eq_mul h2 hcrit
  set e₂ := (1 - endemicUptake P) * q3 P
  set e₁ := (1 - endemicUptake P) *
    (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))
  set e₀ := (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P)
  obtain ⟨lam, lam', hlam, hlam0, hlamd, hlamre⟩ :=
    MathlibExt.CubicHopf.exists_root_curve_affine (e₂ := e₂) (e₁ := e₁) (e₀ := e₀) (μ₀ := κ)
      h2 hcrit (by simpa only [mul_comm] using hs)
  have hre : lam'.re ≠ 0 := by
    rw [hlamre]
    have : 0 < 2 * (charA2 { P with k := κ } + charA1 { P with k := κ } ^ 2) := by positivity
    refine div_ne_zero ?_ this.ne'
    rw [neg_ne_zero]
    simpa only [mul_comm] using hs
  have hpos : ∀ᶠ κ' in 𝓝 κ, 0 < κ' := lt_mem_nhds hκ
  have hcoef : ∀ κ' : ℝ, charA1 { P with k := κ' } = charA1 { P with k := κ } + (κ' - κ) * e₂ ∧
      charA2 { P with k := κ' } = charA2 { P with k := κ } + (κ' - κ) * e₁ ∧
      charA3 { P with k := κ' } = charA3 { P with k := κ } + (κ' - κ) * e₀ := by
    intro κ'
    refine ⟨?_, ?_, ?_⟩
    · change κ' * (1 - endemicUptake P) * q3 P + q1 P =
        κ * (1 - endemicUptake P) * q3 P + q1 P + (κ' - κ) * e₂
      ring
    · change κ' * (1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) + q2 P =
        κ * (1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) + q2 P +
          (κ' - κ) * e₁
      ring
    · change κ' * (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) =
        κ * (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) + (κ' - κ) * e₀
      ring
  have hroot : ∀ᶠ κ' in 𝓝 κ, (linCharpoly (vectorField { P with k := κ' })
      (endemicEquilibrium P)).IsRoot (lam κ') := by
    filter_upwards [hpos, hlam] with κ' hκ' hz
    have hR' : 1 < R0 { P with k := κ' } := hR
    refine (isRoot_endemic_iff (hP.with_k hκ') hR' hp.ne' (lam κ')).2 ?_
    obtain ⟨c1, c2, c3⟩ := hcoef κ'
    rw [c1, c2, c3]
    exact hz
  refine ⟨h2, fun z => by rw [hpoly]; exact hroots z, by rw [hpoly]; exact hmult,
    ⟨lam, lam', hroot, hlam0, hlamd, hre⟩, fun hH ε hε => ?_⟩
  have hF : ContDiffOn ℝ ∞
      (fun q : ℝ × (Fin 3 → ℝ) => vectorField { P with k := q.1 } q.2) univ := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) =>
        P.μ * (1 - q.2 2) - P.μ * q.2 0 - P.β * q.2 0 * q.2 1) _
      fun_prop
    · change ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) =>
        P.β * q.2 0 * q.2 1 - (P.ν + P.μ) * q.2 1) _
      fun_prop
    · change ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => q.1 * (q.2 2 * (1 - q.2 2) *
        (P.δ + P.θ * P.β * q.2 0 * q.2 1 - q.2 2) + P.γ * (1 - q.2 2))) _
      fun_prop
  have heq : ∀ᶠ κ' in 𝓝 κ, vectorField { P with k := κ' } (endemicEquilibrium P) = 0 := by
    filter_upwards [hpos] with κ' hκ'
    have hR' : 1 < R0 { P with k := κ' } := hR
    exact vectorField_endemic (hP.with_k hκ') hR'
  exact hH (fun κ' y => vectorField { P with k := κ' } y) univ (fun _ => endemicEquilibrium P)
    lam lam' κ (√(charA2 { P with k := κ })) isOpen_univ (mem_univ _) hF continuousAt_const heq
    (Real.sqrt_pos.2 h2) (by rw [hpoly]; exact hmult)
    (fun z hz hre0 => by rw [hpoly] at hz; exact himag h1.ne' z hz hre0) hroot hlam0 hlamd hre
    ε hε

/-! ### Main results -/

/-- **Exponential convergence near a linearly stable equilibrium.** Let `x` be an equilibrium of
the incidence-driven vaccination game at which `IsLinearlyStable P x` holds. Then there are
`δ, C, a > 0` such that every solution `c` of `c' = vectorField P c` on `[0, ∞)` with
`‖c 0 - x‖ < δ` satisfies `‖c t - x‖ ≤ C e^{-a t} ‖c 0 - x‖` for all `t ≥ 0`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof
of Theorem 2 (local asymptotic stability from the linearization); A. M. Lyapunov (1892),
Lyapunov's indirect method (`MathlibExt.Analysis.ODE.LinearizedStability`). -/
theorem IsLinearlyStable.exists_decay {P : Params} {x : Fin 3 → ℝ} (h : IsLinearlyStable P x)
    (hx : vectorField P x = 0) :
    ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧ ∀ c : ℝ → Fin 3 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt c (vectorField P (c t)) t) → ‖c 0 - x‖ < δ →
        ∀ t, 0 ≤ t → ‖c t - x‖ ≤ C * Real.exp (-(a * t)) * ‖c 0 - x‖ := by
  refine MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hx
    (hasFDerivAt_vectorField P x) ?_
  intro μ hμ
  apply h
  rw [linCharpoly_vectorField P x]
  have h' := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hμ
  rw [Matrix.charpoly_map] at h'
  exact h'

/-- **Equilibria of the incidence-driven vaccination game** (Della Marca, d'Onofrio, Sensi and
Sottile, Section 3). Let `P` be admissible parameters with `𝓡₀ > 1`.

1. `0 < p_c < 1`.
2. `E^P = (0, 0, 1)` is an equilibrium; it is linearly stable if `γ > γ̄` and linearly unstable
   if `γ < γ̄`.
3. `E⁰ = (1 - p⁰, 0, p⁰)` is an equilibrium with `p⁰ ≥ 0`, and `p⁰ < 1` iff `γ < γ̄`. If
   `δ < 1` then `γ_c < γ̄`. Moreover `γ > γ_c` iff `p⁰ > p_c`, and `γ < γ_c` iff `p⁰ < p_c`.
   `E⁰` is linearly stable if `γ_c < γ < γ̄` and linearly unstable if `γ < γ_c`.
4. `E* = (1/𝓡₀, I*, p*)` is an equilibrium; `I* > 0` iff `γ < γ_c`; if `γ < γ_c` then
   `0 < p* < 1`; every equilibrium `x` with `I > 0` and `p > 0` (`x 1 > 0`, `x 2 > 0`) is `E*`;
   and at `γ = γ_c` the equilibria `E*` and `E⁰` coincide.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3
(Eqs. (7)–(9), the equilibria `E^P`, `E⁰`, `E*` and the thresholds `γ̄`, `γ_c`) and Appendix
A.1–A.2 (instability by linearization). -/
theorem equilibria (P : Params) (hP : P.Admissible) (hR : 1 < R0 P) :
    (0 < criticalCoverage P ∧ criticalCoverage P < 1) ∧
    (vectorField P vaccinatedEquilibrium = 0 ∧
      (pushThreshold P < P.γ → IsLinearlyStable P vaccinatedEquilibrium) ∧
      (P.γ < pushThreshold P → IsLinearlyUnstable P vaccinatedEquilibrium)) ∧
    (vectorField P (diseaseFreeEquilibrium P) = 0 ∧ 0 ≤ diseaseFreeUptake P ∧
      (diseaseFreeUptake P < 1 ↔ P.γ < pushThreshold P) ∧
      (P.δ < 1 → criticalPush P < pushThreshold P) ∧
      (criticalPush P < P.γ ↔ criticalCoverage P < diseaseFreeUptake P) ∧
      (P.γ < criticalPush P ↔ diseaseFreeUptake P < criticalCoverage P) ∧
      (criticalPush P < P.γ → P.γ < pushThreshold P →
        IsLinearlyStable P (diseaseFreeEquilibrium P)) ∧
      (P.γ < criticalPush P → IsLinearlyUnstable P (diseaseFreeEquilibrium P))) ∧
    (vectorField P (endemicEquilibrium P) = 0 ∧
      (0 < endemicEquilibrium P 1 ↔ P.γ < criticalPush P) ∧
      (P.γ < criticalPush P → 0 < endemicUptake P ∧ endemicUptake P < 1) ∧
      (∀ x : Fin 3 → ℝ, vectorField P x = 0 → 0 < x 1 → 0 < x 2 → x = endemicEquilibrium P) ∧
      (P.γ = criticalPush P → endemicEquilibrium P = diseaseFreeEquilibrium P)) := by
  obtain ⟨hμ, hβ, hν, hk, hδ, hθ, hγ0⟩ := hP.facts
  have hνμ := nu_add_mu_pos hP
  have hpc := criticalCoverage_pos hR
  have hpc1 := criticalCoverage_lt_one hR
  have hS := beta_mul_inv_R0 hP
  obtain ⟨hp0, -, -, -⟩ := diseaseFreeUptake_facts hP
  obtain ⟨hiff1, hiff2⟩ := diseaseFreeUptake_iff hP hR
  have hpcS : criticalCoverage P = 1 - 1 / R0 P := rfl
  refine ⟨⟨hpc, hpc1⟩, ⟨vectorField_vaccinated P, fun h => ?_, fun h => ?_⟩,
    ⟨vectorField_diseaseFree hP, hp0, diseaseFreeUptake_lt_one_iff hP, fun h => ?_, hiff1, hiff2,
      fun h h' => ?_, fun h => ?_⟩,
    ⟨vectorField_endemic hP hR, ?_, fun h => ?_,
      fun x hx h1 h2 => eq_endemic_of_eq_zero hP hR hx h1 h2, endemic_eq_diseaseFree hP hR⟩⟩
  · intro z hz
    rcases (isRoot_vaccinated P z).1 hz with rfl | rfl | rfl
    · simpa using hμ
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_re]
      exact mul_neg_of_pos_of_neg hk (by linarith)
  · exact ⟨_, (isRoot_vaccinated P _).2 (Or.inr (Or.inr rfl)),
      by simp only [Complex.ofReal_re]; exact mul_pos hk (by linarith)⟩
  · unfold criticalPush pushThreshold
    nlinarith
  · have hp01 := (diseaseFreeUptake_lt_one_iff hP).2 h'
    have hlt := hiff1.1 h
    have hdisc : 0 < P.δ ^ 2 + 4 * P.γ := by
      by_contra hc
      push Not at hc
      have hδ0 : P.δ = 0 := by nlinarith
      have hγ1 : P.γ = 0 := by nlinarith
      unfold criticalPush at h
      rw [hδ0, hγ1] at h
      nlinarith
    have hsq := Real.sqrt_pos.2 hdisc
    intro z hz
    rcases (isRoot_diseaseFree hP z).1 hz with rfl | rfl | rfl
    · simpa using hμ
    · simp only [Complex.ofReal_re]
      have : P.β * (1 - diseaseFreeUptake P) < P.β * (1 / R0 P) :=
        mul_lt_mul_of_pos_left (by linarith) hβ
      linarith
    · simp only [Complex.ofReal_re, neg_lt_zero]
      have : 0 < 1 - diseaseFreeUptake P := by linarith
      positivity
  · have hlt := hiff2.1 h
    refine ⟨_, (isRoot_diseaseFree hP _).2 (Or.inr (Or.inl rfl)), ?_⟩
    simp only [Complex.ofReal_re]
    have : P.β * (1 / R0 P) < P.β * (1 - diseaseFreeUptake P) :=
      mul_lt_mul_of_pos_left (by linarith) hβ
    linarith
  · rw [← endemicUptake_lt_iff hP hR]
    change 0 < P.μ / (P.ν + P.μ) * (criticalCoverage P - endemicUptake P) ↔ _
    constructor
    · intro h
      have := (mul_pos_iff_of_pos_left (by positivity : 0 < P.μ / (P.ν + P.μ))).1 h
      linarith
    · intro h
      have := sub_pos.2 h
      positivity
  · obtain ⟨-, hp, hp1, -⟩ := endemic_pos hP hR h
    exact ⟨hp, hp1⟩

/-- **Routh–Hurwitz analysis of the endemic equilibrium for `W ≥ 0`** (Della Marca, d'Onofrio,
Sensi and Sottile, Theorem 2, first part). Let `P` be admissible parameters with `𝓡₀ > 1` and
`γ < γ_c`, so that `I* > 0`, and let `W = hopfIndex P`.

1. `I* > 0`, `0 < p* < 1` and `q₁, q₂, q₃ > 0`.
2. The characteristic polynomial of the linearization at `E*` is `λ³ + a₁ λ² + a₂ λ + a₃`, with
   `a₁, a₂, a₃ > 0`.
3. (Routh–Hurwitz) `E*` is linearly stable iff `a₃ < a₁ a₂`, and linearly unstable if
   `a₁ a₂ < a₃`.
4. If `W > 0`, then `E*` is linearly stable for every switching rate `k > 0` (the parameters
   `P` with `k` replaced, which leave `E*` unchanged).
5. If `W = 0`, there is a rate `k₀ > 0` such that, for `k > 0`, `E*` is linearly stable iff
   `k ≠ k₀`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Eq. (10) and Theorem 2 with its proof (the characteristic polynomial and the Routh–Hurwitz
function `f(k) = b₀ k² + b₁ k + b₂`). -/
theorem endemic_stability (P : Params) (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) :
    (0 < endemicEquilibrium P 1 ∧ 0 < endemicUptake P ∧ endemicUptake P < 1 ∧ 0 < q1 P ∧
      0 < q2 P ∧ 0 < q3 P) ∧
    linCharpoly (vectorField P) (endemicEquilibrium P) =
      X ^ 3 + C (charA1 P : ℂ) * X ^ 2 + C (charA2 P : ℂ) * X + C (charA3 P : ℂ) ∧
    (0 < charA1 P ∧ 0 < charA2 P ∧ 0 < charA3 P) ∧
    (IsLinearlyStable P (endemicEquilibrium P) ↔ charA3 P < charA1 P * charA2 P) ∧
    (charA1 P * charA2 P < charA3 P → IsLinearlyUnstable P (endemicEquilibrium P)) ∧
    (0 < hopfIndex P → ∀ κ, 0 < κ →
      IsLinearlyStable { P with k := κ } (endemicEquilibrium P)) ∧
    (hopfIndex P = 0 → ∃ κ₀, 0 < κ₀ ∧ ∀ κ, 0 < κ →
      (IsLinearlyStable { P with k := κ } (endemicEquilibrium P) ↔ κ ≠ κ₀)) := by
  obtain ⟨hI, hp, hp1, h1, h2, h3⟩ := endemic_pos hP hR hγ
  obtain ⟨hμ, hβ, -, -, -, hθ, -⟩ := hP.facts
  have h1p : 0 < 1 - endemicUptake P := by linarith
  have hb0 : 0 < (1 - endemicUptake P) ^ 2 * q3 P *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) := by
    positivity
  have hb2 : 0 < q1 P * q2 P := by positivity
  have hstab : ∀ κ, 0 < κ → (IsLinearlyStable { P with k := κ } (endemicEquilibrium P) ↔
      0 < charA1 { P with k := κ } * charA2 { P with k := κ } - charA3 { P with k := κ }) := by
    intro κ hκ
    have hR' : 1 < R0 { P with k := κ } := hR
    have hγ' : ({ P with k := κ } : Params).γ < criticalPush { P with k := κ } := hγ
    rw [sub_pos]
    exact isLinearlyStable_endemic_iff (hP.with_k hκ) hR' hγ'
  have hW := hopfIndex_eq hp1
  refine ⟨endemic_pos hP hR hγ, linCharpoly_endemic hP hR hp.ne', charA_pos hP hR hγ,
    isLinearlyStable_endemic_iff hP hR hγ, isLinearlyUnstable_endemic hP hR hγ, ?_, ?_⟩
  · intro hWpos κ hκ
    rw [hstab κ hκ, routhHurwitz_quadratic]
    exact MathlibExt.CubicHopf.quadratic_pos_of_pos hb0 hb2 (by rw [hW]; positivity) hκ.le
  · intro hW0
    have hD := hW.trans (show (1 - endemicUptake P) * hopfIndex P = 0 by rw [hW0, mul_zero])
    refine ⟨√(q1 P * q2 P / ((1 - endemicUptake P) ^ 2 * q3 P *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)))),
      Real.sqrt_pos.2 (div_pos hb2 hb0), fun κ hκ => ?_⟩
    rw [hstab κ hκ, routhHurwitz_quadratic,
      MathlibExt.CubicHopf.quadratic_eq_mul_sq_of_eq_zero hb0 hb2.le hD]
    constructor
    · intro h he
      rw [he, sub_self] at h
      simp at h
    · intro h
      have : κ - √(q1 P * q2 P / ((1 - endemicUptake P) ^ 2 * q3 P *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)))) ≠ 0 :=
        sub_ne_zero.2 h
      positivity

/-- **Hopf bifurcations of the endemic equilibrium for `W < 0`** (Della Marca, d'Onofrio, Sensi
and Sottile, Theorem 2, second part). Let `P` be admissible parameters with `𝓡₀ > 1`, `γ < γ_c`
and `W = hopfIndex P < 0`, and write `P_k` for `P` with switching rate `k` (which leaves `E*`
unchanged). There are rates `0 < k₁ < k₂` such that:

1. `E*` is linearly stable for `P_k` if `0 < k < k₁` or `k > k₂`, and linearly unstable if
   `k₁ < k < k₂`;
2. at `k = k₁` and at `k = k₂`, `a₂ > 0`, the eigenvalues of the linearization at `E*` are
   exactly `-a₁`, `iω` and `-iω` with `ω = √a₂`, and `iω` is a simple root of the
   characteristic polynomial;
3. at `k = k₁` and at `k = k₂` there are a curve `λ` of eigenvalues of the linearizations of
   `P_k` at `E*` for `k` near `kᵢ`, with `λ(kᵢ) = iω`, and `λ'` such that `λ` has derivative `λ'`
   at `kᵢ` and `Re λ' ≠ 0`;
4. if the Hopf theorem `HopfBifurcationTheorem 3` holds, then at `k = k₁` and at `k = k₂`, for
   every `ε > 0` there are a rate `k'` with `|k' - kᵢ| < ε` and a nonconstant `T`-periodic
   solution `c` of the model with parameters `P_{k'}`, with `|T - 2π / ω| < ε`, that stays within
   `ε` of `E*`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3,
Theorem 2 and its proof (the roots `k₁ < k₂` of `f`, the non-zero speed `f'(kᵢ) = ±√Δ` and the
Hopf bifurcations at `kᵢ`); Marsden and McCracken (1976) (the Hopf theorem stated as
`HopfBifurcationTheorem`). -/
theorem hopf_bifurcation (P : Params) (hP : P.Admissible) (hR : 1 < R0 P)
    (hγ : P.γ < criticalPush P) (hW : hopfIndex P < 0) :
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ k₁ < k₂ ∧
      (∀ κ, 0 < κ → (κ < k₁ ∨ k₂ < κ) →
        IsLinearlyStable { P with k := κ } (endemicEquilibrium P)) ∧
      (∀ κ, k₁ < κ → κ < k₂ → IsLinearlyUnstable { P with k := κ } (endemicEquilibrium P)) ∧
      ∀ κ ∈ ({k₁, k₂} : Set ℝ),
        0 < charA2 { P with k := κ } ∧
        (∀ z : ℂ, (linCharpoly (vectorField { P with k := κ }) (endemicEquilibrium P)).IsRoot z ↔
          z = -(charA1 { P with k := κ } : ℂ) ∨
            z = (√(charA2 { P with k := κ }) : ℂ) * Complex.I ∨
            z = -((√(charA2 { P with k := κ }) : ℂ) * Complex.I)) ∧
        (linCharpoly (vectorField { P with k := κ }) (endemicEquilibrium P)).rootMultiplicity
          ((√(charA2 { P with k := κ }) : ℂ) * Complex.I) = 1 ∧
        (∃ (lam : ℝ → ℂ) (lam' : ℂ),
          (∀ᶠ κ' in 𝓝 κ, (linCharpoly (vectorField { P with k := κ' })
            (endemicEquilibrium P)).IsRoot (lam κ')) ∧
          lam κ = (√(charA2 { P with k := κ }) : ℂ) * Complex.I ∧ HasDerivAt lam lam' κ ∧
          lam'.re ≠ 0) ∧
        (HopfBifurcationTheorem 3 → ∀ ε > 0, ∃ κ' T : ℝ, ∃ c : ℝ → Fin 3 → ℝ, |κ' - κ| < ε ∧
          0 < T ∧ |T - 2 * π / √(charA2 { P with k := κ })| < ε ∧
          IsIntegralCurve c (fun _ y => vectorField { P with k := κ' } y) ∧
          (∀ t, c (t + T) = c t) ∧ (∃ t, c t ≠ c 0) ∧
          ∀ t, dist (c t) (endemicEquilibrium P) < ε) := by
  obtain ⟨hI, hp, hp1, h1, h2, h3⟩ := endemic_pos hP hR hγ
  obtain ⟨hμ, hβ, -, -, -, hθ, -⟩ := hP.facts
  have h1p : 0 < 1 - endemicUptake P := by linarith
  have hb0 : 0 < (1 - endemicUptake P) ^ 2 * q3 P *
      (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) := by
    positivity
  have hb2 : 0 < q1 P * q2 P := by positivity
  have hneg := (hopfIndex_eq hp1).trans_lt (mul_neg_of_pos_of_neg h1p hW)
  obtain ⟨hΔ, hk₁, h12, hfac, hiff, hd₁, hd₂⟩ :=
    MathlibExt.CubicHopf.quadratic_neg_iff_of_neg hb0 hb2 hneg
  have hR' : ∀ κ : ℝ, 1 < R0 { P with k := κ } := fun _ => hR
  have hγ' : ∀ κ : ℝ, ({ P with k := κ } : Params).γ < criticalPush { P with k := κ } :=
    fun _ => hγ
  refine ⟨_, _, hk₁, h12, fun κ hκ hout => ?_, fun κ hκ₁ hκ₂ => ?_, ?_⟩
  · refine (isLinearlyStable_endemic_iff (hP.with_k hκ) (hR' κ) (hγ' κ)).2 ?_
    rw [← sub_pos, routhHurwitz_quadratic]
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := (hiff κ).1 hlt
      rcases hout with h | h <;> linarith [this.1, this.2]
    · rw [hfac] at heq
      rcases mul_eq_zero.1 heq with h0 | h0
      · rcases mul_eq_zero.1 h0 with h00 | h00
        · exact hb0.ne' h00
        · rcases hout with h | h <;> linarith [sub_eq_zero.1 h00]
      · rcases hout with h | h <;> linarith [sub_eq_zero.1 h0]
  · have hκ : 0 < κ := hk₁.trans hκ₁
    refine isLinearlyUnstable_endemic (hP.with_k hκ) (hR' κ) (hγ' κ) ?_
    rw [← sub_neg, routhHurwitz_quadratic]
    exact (hiff κ).2 ⟨hκ₁, hκ₂⟩
  · intro κ hκmem
    have hκ : 0 < κ := by
      rcases hκmem with h | h
      · rw [h]; exact hk₁
      · rw [Set.mem_singleton_iff.1 h]; exact hk₁.trans h12
    have hcrit : charA3 { P with k := κ } =
        charA1 { P with k := κ } * charA2 { P with k := κ } := by
      have h0 := routhHurwitz_quadratic P κ
      rw [hfac] at h0
      rcases hκmem with h | h
      · rw [h, sub_self, mul_zero, zero_mul] at h0
        rw [h]
        linarith
      · rw [Set.mem_singleton_iff.1 h, sub_self, mul_zero] at h0
        rw [Set.mem_singleton_iff.1 h]
        linarith
    have hsq : 0 < √(((1 - endemicUptake P) * (q1 P ^ 2 * q3 P + P.θ * P.μ * endemicUptake P *
        (P.β * endemicEquilibrium P 1) * (P.β * endemicEquilibrium P 1 - P.ν))) ^ 2 -
        4 * ((1 - endemicUptake P) ^ 2 * q3 P *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) *
        (q1 P * q2 P)) := Real.sqrt_pos.2 hΔ
    have hsκ : (1 - endemicUptake P) * q3 P * charA2 { P with k := κ } +
        charA1 { P with k := κ } * ((1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) -
        (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) =
        2 * ((1 - endemicUptake P) ^ 2 * q3 P *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) * κ +
        (1 - endemicUptake P) * (q1 P ^ 2 * q3 P + P.θ * P.μ * endemicUptake P *
          (P.β * endemicEquilibrium P 1) * (P.β * endemicEquilibrium P 1 - P.ν)) := by
      change (1 - endemicUptake P) * q3 P * (κ * (1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1)) + q2 P) +
        (κ * (1 - endemicUptake P) * q3 P + q1 P) * ((1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) -
        (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) = _
      unfold q1 q2
      ring
    have hs : (1 - endemicUptake P) * q3 P * charA2 { P with k := κ } +
        charA1 { P with k := κ } * ((1 - endemicUptake P) *
          (q1 P * q3 P + P.θ * P.μ * endemicUptake P * (P.β * endemicEquilibrium P 1))) -
        (1 - endemicUptake P) * q2 P * (q3 P + P.θ * P.μ * endemicUptake P) ≠ 0 := by
      rw [hsκ]
      rcases hκmem with h | h
      · rw [h, hd₁]; exact neg_ne_zero.2 hsq.ne'
      · rw [Set.mem_singleton_iff.1 h, hd₂]; exact hsq.ne'
    exact hopf_at hP hR hγ hκ hcrit hs

end Domains.Biology.Epidemiology.IncidenceDrivenVaccinationGame
