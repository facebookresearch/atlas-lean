/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import WantedExt.Biology.CoupledLamellipodiaWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stability and optimal control of a dengue model with fractional-order transmission and recovery

Sk, Bal, Biswas and Sardar derive a host–vector model of dengue with Mittag-Leffler waiting times
for transmission and recovery: their tails are power laws at orders below `1`, and they are
exponential at order `1`. Its mean-field equations carry tempered Riemann–Liouville derivatives
`e^{-μ t} D^{1-γ}[e^{μ t} F(t)]` of orders `1-α`, `1-β` and `1-p`, with `0 < α ≤ 1` and
`0 < β ≤ p ≤ 1`. For nonnegative continuous `F` and `μ > 0` the paper replaces such a derivative,
of order `1-γ`, by `μ^{1-γ} F(t)` (its Theorem 2.1, Eqs. (4.10), (5.20) and (5.42)); at `γ = 1` both
are `F(t)`. So the tempered memory terms act as constant effective rates, and the
modified system (5.43) is a system of ordinary differential equations. The source states its
Propositions 5.1–5.4 and Theorem 6.1 for the fractional model, and its proofs work with the
effective-rate system. This file states the results for the effective-rate system; the
fractional derivatives themselves do not occur in it.

* `Params`: the model parameters `N_H, Π_V, μ_H, μ_V, b, C, α, β, p, β_V^H, β_H^V`;
  `Params.Valid`: they are positive, `α ≤ 1` and `β ≤ p ≤ 1`.
* `Params.field`: the effective-rate system (the source's (5.43)) for `(S_H, I_H, I_V)`, with
  effective human infection rate `b^α β_V^H μ_V^{1-α} / N_H` per susceptible human and infected
  vector, effective recovery rate `μ_H^{1-β} / C^β`, and effective vector infection rate
  `b^p β_H^V μ_H^{1-p} / (N_H C^p)`.
* `Params.reproductionNumber`: the number `R₀` of the paper's Eq. (4.18).
* `Params.attractingRegion`: the region `T` of Eq. (4.9), with `Params.interiorRegion` its interior.
* `Params.controlledField`, `cost`: the controlled five-compartment system of Section 6 with
  effective rates, and the cost functional of its Eq. (6.2).

## Main statements

* `dfe_isAsymptoticallyStable`, `dfe_not_isLyapunovStable`, `dfe_isGloballyAsymptoticallyStableOn`:
  the disease-free equilibrium is locally asymptotically stable for `R₀ < 1`, unstable for
  `R₀ > 1`, and globally asymptotically stable on `T` for `R₀ < 1`.
* `exists_positive_equilibrium_iff`, `positive_equilibrium_eq`: a positive equilibrium exists if
  and only if `R₀ > 1`, it is unique and its infected vector density has the closed form of the
  paper's Eqs. (5.23)–(5.24).
* `endemic_isAsymptoticallyStable`, `endemic_isGloballyAsymptoticallyStableOn`: the endemic
  equilibrium is locally asymptotically stable and globally asymptotically stable in the interior
  of `T` for `R₀ > 1`.
* `exists_optimal_control`: the optimal control problem with personal protection, larvicide
  and adulticide controls has an optimal control.

## Reference

* Tahajuddin Sk, Kaushik Bal, Santosh Biswas and Tridip Sardar, *Global stability and optimal
  control in a single-strain dengue model with fractional-order transmission and recovery
  process*, arXiv:2402.11974v2 (2024), Sections 2–6,
  <https://doi.org/10.48550/arXiv.2402.11974>; published in Mathematical Methods in the Applied
  Sciences 48 (15) (2025), 14459–14487, <https://doi.org/10.1002/mma.11191>.
-/

@[expose] public section

namespace WantedExt.Biology.FractionalOrderDengueWanted

open Set Filter Topology MeasureTheory intervalIntegral
open MathlibExt.Analysis.ODE (IsForwardSolution IsLyapunovStable)

/-- The parameters of the dengue model: the constant human population `N_H`, the vector
recruitment rate `Π_V`, the human and vector death rates `μ_H` and `μ_V`, the biting rate `b`,
the recovery time scale `C`, the orders `α`, `β`, `p` of the memory kernels, and the
transmission coefficients `β_V^H` (vector to human) and `β_H^V` (human to vector), which are
probabilities only when they are at most `1`. -/
structure Params where
  /-- The constant total human population `N_H`. -/
  NH : ℝ
  /-- The vector recruitment rate `Π_V`. -/
  PiV : ℝ
  /-- The human birth and death rate `μ_H`. -/
  μH : ℝ
  /-- The vector death rate `μ_V`. -/
  μV : ℝ
  /-- The biting rate `b`. -/
  b : ℝ
  /-- The recovery time scale `C`. -/
  C : ℝ
  /-- The order `α` of the memory kernel of vector-to-human transmission. -/
  α : ℝ
  /-- The order `β` of the memory kernel of recovery. -/
  β : ℝ
  /-- The order `p` of the memory kernel of human-to-vector transmission. -/
  p : ℝ
  /-- The positive coefficient `β_V^H` of transmission from an infected vector to a susceptible
  human, a probability only when it is at most `1`. -/
  βVH : ℝ
  /-- The positive coefficient `β_H^V` of transmission from an infected human to a susceptible
  vector, a probability only when it is at most `1`. -/
  βHV : ℝ

namespace Params

variable (P : Params)

/-- The parameters are admissible: all are positive, `α ≤ 1`, and `β ≤ p ≤ 1`. The transmission
coefficients `β_V^H` and `β_H^V` are not bounded by `1`; they are probabilities only when they
are. -/
def Valid : Prop :=
  0 < P.NH ∧ 0 < P.PiV ∧ 0 < P.μH ∧ 0 < P.μV ∧ 0 < P.b ∧ 0 < P.C ∧ 0 < P.α ∧ P.α ≤ 1 ∧
    0 < P.β ∧ P.β ≤ P.p ∧ P.p ≤ 1 ∧ 0 < P.βVH ∧ 0 < P.βHV

/-- The effective rate `b^α β_V^H μ_V^{1-α} / N_H` at which an infected vector infects a
susceptible human. -/
noncomputable def humanInfectionRate : ℝ :=
  P.b ^ P.α * P.βVH * P.μV ^ (1 - P.α) / P.NH

/-- The effective recovery rate `μ_H^{1-β} / C^β` of an infected human. -/
noncomputable def recoveryRate : ℝ := P.μH ^ (1 - P.β) / P.C ^ P.β

/-- The effective rate `b^p β_H^V μ_H^{1-p} / (N_H C^p)` at which an infected human infects a
susceptible vector. -/
noncomputable def vectorInfectionRate : ℝ :=
  P.b ^ P.p * P.βHV * P.μH ^ (1 - P.p) / (P.NH * P.C ^ P.p)

/-- **The effective-rate dengue system** for `x = (S_H, I_H, I_V)`, the source's modified system
(5.43), obtained from its reduced fractional system (4.8) by replacing each tempered derivative
by its effective rate (5.42): with `a` the effective human
infection rate, `r` the effective recovery rate and `c` the effective vector infection rate,

`S_H' = μ_H N_H - a S_H I_V - μ_H S_H`,
`I_H' = a S_H I_V - r I_H - μ_H I_H`,
`I_V' = c (Π_V / μ_V - I_V) I_H - μ_V I_V`. -/
noncomputable def field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.μH * P.NH - P.humanInfectionRate * x 0 * x 2 - P.μH * x 0,
    P.humanInfectionRate * x 0 * x 2 - P.recoveryRate * x 1 - P.μH * x 1,
    P.vectorInfectionRate * (P.PiV / P.μV - x 2) * x 1 - P.μV * x 2]

/-- The reproduction number
`R₀ = √(Π_V b^{α+p} β_V^H β_H^V C^β / (N_H C^p μ_V^{1+α} μ_H^{p-β} (μ_H^β C^β + 1)))`. -/
noncomputable def reproductionNumber : ℝ :=
  Real.sqrt (P.PiV * P.b ^ (P.α + P.p) * P.βVH * P.βHV * P.C ^ P.β /
    (P.NH * P.C ^ P.p * P.μV ^ (1 + P.α) * P.μH ^ (P.p - P.β) *
      (P.μH ^ P.β * P.C ^ P.β + 1)))

/-- The disease-free equilibrium `(N_H, 0, 0)`. -/
def diseaseFree : Fin 3 → ℝ := ![P.NH, 0, 0]

/-- The region `T = {(S_H, I_H, I_V) ∈ ℝ³₊₀ : S_H + I_H ≤ N_H, I_V ≤ Π_V / μ_V}`. -/
def attractingRegion : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ P.NH ∧ x 2 ≤ P.PiV / P.μV}

/-- The topological interior of the region `T`, which the source's (4.9) calls the interior of `T`:
`S_H, I_H, I_V > 0`, `S_H + I_H < N_H`, `I_V < Π_V / μ_V`. -/
def interiorRegion : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ x 0 + x 1 < P.NH ∧ x 2 < P.PiV / P.μV}

/-- The effective-rate constant `A = a + a c μ_H N_H / (μ_V (r + μ_H))` of the paper's Eq. (5.24),
with `a`, `c`, `r` the effective rates; the infected vector density of the endemic equilibrium is
`μ_H (R₀² - 1) / A`. -/
noncomputable def endemicConstant : ℝ :=
  P.humanInfectionRate + P.humanInfectionRate * P.vectorInfectionRate * P.μH * P.NH /
    (P.μV * (P.recoveryRate + P.μH))

end Params

/-- **Asymptotic stability** of a point `xs` for `x' = f x`: it is Lyapunov stable
(`MathlibExt.Analysis.ODE.IsLyapunovStable`) and every forward solution that starts close enough
converges to it. This is `CoupledLamellipodiaWanted.IsLocallyAsymptoticallyStable`. -/
abbrev IsAsymptoticallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (xs : E) : Prop :=
  WantedExt.Biology.CoupledLamellipodiaWanted.IsLocallyAsymptoticallyStable f xs

/-- **Global asymptotic stability on a set** `A`: `xs` is Lyapunov stable relative to the forward
solutions that start in `A` (for every `ε > 0` there is `r > 0` such that such a solution with
`‖x 0 - xs‖ < r` stays within `ε` of `xs`), and every forward solution that starts in `A`
converges to `xs`. -/
def IsGloballyAsymptoticallyStableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (A : Set E) (xs : E) : Prop :=
  (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → ‖x 0 - xs‖ < r →
    ∀ t, 0 ≤ t → ‖x t - xs‖ < ε) ∧
  ∀ x : ℝ → E, IsForwardSolution f x → x 0 ∈ A → Tendsto x atTop (𝓝 xs)

/-- **Local stability of the disease-free equilibrium.** For admissible parameters with
`R₀ < 1` the disease-free equilibrium `(N_H, 0, 0)` of the effective-rate system is asymptotically
stable.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Proposition 5.1, stated there for the
fractional model; the proof works with the effective rates (5.42). -/
theorem_wanted dfe_isAsymptoticallyStable (P : Params) (hP : P.Valid)
    (h : P.reproductionNumber < 1) : IsAsymptoticallyStable P.field P.diseaseFree

/-- **Instability of the disease-free equilibrium.** For admissible parameters with `R₀ > 1`
the disease-free equilibrium of the effective-rate system is not Lyapunov stable.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Proposition 5.1, stated there for the
fractional model; the proof works with the effective rates (5.42). -/
theorem_wanted dfe_not_isLyapunovStable (P : Params) (hP : P.Valid)
    (h : 1 < P.reproductionNumber) : ¬ IsLyapunovStable P.field P.diseaseFree

/-- **Global stability of the disease-free equilibrium.** For admissible parameters with
`R₀ < 1` the disease-free equilibrium is globally asymptotically stable on the region `T`.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Proposition 5.2, stated there for the
fractional model; the proof works with the modified system (5.43). -/
theorem_wanted dfe_isGloballyAsymptoticallyStableOn (P : Params) (hP : P.Valid)
    (h : P.reproductionNumber < 1) :
    IsGloballyAsymptoticallyStableOn P.field P.attractingRegion P.diseaseFree

/-- **Existence of an endemic equilibrium.** For admissible parameters, the effective-rate
system has an equilibrium with all three coordinates positive if and only if `R₀ > 1`;
`positive_equilibrium_eq` gives its uniqueness.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Section 5.4, Eq. (5.23) and the
paragraph after it, for the effective rates (5.42). -/
theorem_wanted exists_positive_equilibrium_iff (P : Params) (hP : P.Valid) :
    (∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ P.field x = 0) ↔ 1 < P.reproductionNumber

/-- **Uniqueness and closed form of the endemic equilibrium.** For admissible parameters with
`R₀ > 1`, every equilibrium of the effective-rate system with all three coordinates positive has
`I_V = μ_H (R₀² - 1) / A`, with `A` the constant `Params.endemicConstant`, and any two such
equilibria are equal.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Section 5.4, Eqs. (5.22)–(5.24), for
the effective rates (5.42). -/
theorem_wanted positive_equilibrium_eq (P : Params) (hP : P.Valid)
    (h : 1 < P.reproductionNumber) :
    (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → P.field x = 0 →
      x 2 = P.μH * (P.reproductionNumber ^ 2 - 1) / P.endemicConstant) ∧
    ∀ x y : Fin 3 → ℝ, (∀ i, 0 < x i) → P.field x = 0 → (∀ i, 0 < y i) → P.field y = 0 → x = y

/-- **Local stability of the endemic equilibrium.** For admissible parameters with `R₀ > 1`,
every equilibrium of the effective-rate system with positive coordinates is asymptotically stable.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Proposition 5.3, stated there for the
fractional model; the proof works with the effective rates (5.42). -/
theorem_wanted endemic_isAsymptoticallyStable (P : Params) (hP : P.Valid)
    (h : 1 < P.reproductionNumber) :
    ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → P.field x = 0 → IsAsymptoticallyStable P.field x

/-- **Global stability of the endemic equilibrium.** For admissible parameters with `R₀ > 1`,
every equilibrium of the effective-rate system with positive coordinates is globally asymptotically
stable on the interior of the region `T`.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Proposition 5.4, stated there for the
fractional model; the proof works with the modified system (5.43). -/
theorem_wanted endemic_isGloballyAsymptoticallyStableOn (P : Params) (hP : P.Valid)
    (h : 1 < P.reproductionNumber) :
    ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → P.field x = 0 →
      IsGloballyAsymptoticallyStableOn P.field P.interiorRegion x

namespace Params

variable (P : Params)

/-- The vector field of the controlled effective-rate system, the source's control system (6.1)
with the tempered derivatives replaced by the effective rates (5.42), for
`x = (S_H, I_H, R_H, S_V, I_V)`, with the controls `ψ` (personal protection), `ζ` (larvicide) and
`κ` (adulticide) and the adulticide mortality coefficient `c_m`: with `a`, `r`, `c` the effective
rates,

`S_H' = μ_H N_H - a (1 - ψ) S_H I_V - μ_H S_H`,
`I_H' = a (1 - ψ) S_H I_V - r I_H - μ_H I_H`,
`R_H' = r I_H - μ_H R_H`,
`S_V' = Π_V (1 - ζ) - c (1 - ψ) S_V I_H - (μ_V + c_m κ) S_V`,
`I_V' = c (1 - ψ) S_V I_H - (μ_V + c_m κ) I_V`. -/
noncomputable def controlledField (cm ψ ζ κ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.μH * P.NH - P.humanInfectionRate * (1 - ψ) * x 0 * x 4 - P.μH * x 0,
    P.humanInfectionRate * (1 - ψ) * x 0 * x 4 - P.recoveryRate * x 1 - P.μH * x 1,
    P.recoveryRate * x 1 - P.μH * x 2,
    P.PiV * (1 - ζ) - P.vectorInfectionRate * (1 - ψ) * x 3 * x 1 - (P.μV + cm * κ) * x 3,
    P.vectorInfectionRate * (1 - ψ) * x 3 * x 1 - (P.μV + cm * κ) * x 4]

end Params

/-- The weights `A₁, A₂, B₁, …, B₆` of the cost functional. -/
structure CostWeights where
  /-- The weight `A₁` of the vector population. -/
  A1 : ℝ
  /-- The weight `A₂` of the infected humans. -/
  A2 : ℝ
  /-- The weight `B₁` of the larvicide cost `S_V ζ`. -/
  B1 : ℝ
  /-- The weight `B₂` of the quadratic larvicide cost. -/
  B2 : ℝ
  /-- The weight `B₃` of the adulticide cost `N_V κ`. -/
  B3 : ℝ
  /-- The weight `B₄` of the quadratic adulticide cost. -/
  B4 : ℝ
  /-- The weight `B₅` of the protection cost `N_H ψ`. -/
  B5 : ℝ
  /-- The weight `B₆` of the quadratic protection cost. -/
  B6 : ℝ

/-- The weights are admissible: all are nonnegative and the three quadratic weights
`B₂, B₄, B₆` are positive. -/
def CostWeights.Valid (W : CostWeights) : Prop :=
  0 ≤ W.A1 ∧ 0 ≤ W.A2 ∧ 0 ≤ W.B1 ∧ 0 < W.B2 ∧ 0 ≤ W.B3 ∧ 0 < W.B4 ∧ 0 ≤ W.B5 ∧ 0 < W.B6

/-- A control function on `[0, T]`: a.e. measurable there, with values in `[0, 1]`. -/
def IsControl (T : ℝ) (u : ℝ → ℝ) : Prop :=
  AEMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t ∈ Icc (0 : ℝ) 1

/-- `x` is the state of the controlled system for the controls `ψ, ζ, κ` on `[0, T]` and the
initial value `x₀`: it is continuous on `[0, T]`, starts at `x₀`, and satisfies the integral form
`x(t) = x₀ + ∫₀ᵗ controlledField (ψ s) (ζ s) (κ s) (x s) ds` of the system for every
`t ∈ [0, T]`. -/
def IsControlledState (P : Params) (cm T : ℝ) (ψ ζ κ : ℝ → ℝ) (x₀ : Fin 5 → ℝ)
    (x : ℝ → Fin 5 → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, P.controlledField cm (ψ s) (ζ s) (κ s) (x s)

/-- The cost functional
`J = ∫₀ᵀ (A₁ N_V + A₂ I_H + B₁ S_V ζ + ½ B₂ ζ² + B₃ N_V κ + ½ B₄ κ² + B₅ N_H ψ + ½ B₆ ψ²) dt`
with `N_V = S_V + I_V`, along the state `x`. -/
noncomputable def cost (P : Params) (W : CostWeights) (T : ℝ) (ψ ζ κ : ℝ → ℝ)
    (x : ℝ → Fin 5 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (W.A1 * (x t 3 + x t 4) + W.A2 * x t 1 + W.B1 * x t 3 * ζ t + W.B2 / 2 * ζ t ^ 2 +
      W.B3 * (x t 3 + x t 4) * κ t + W.B4 / 2 * κ t ^ 2 + P.NH * W.B5 * ψ t +
      W.B6 / 2 * ψ t ^ 2)

/-- **Existence of an optimal control.** Let the parameters and the weights be admissible, let
`c_m > 0`, `T > 0` and let the initial state `x₀` of `(S_H, I_H, R_H, S_V, I_V)` be nonnegative.
Among all triples of controls `(ψ, ζ, κ)` on `[0, T]` with values in `[0, 1]`, together with the
states of the controlled effective-rate system that they produce, there is an admissible pair whose
cost is at most the cost of every admissible pair.

Source: Sk, Bal, Biswas and Sardar, arXiv:2402.11974v2, Section 6, Eqs. (6.1)–(6.4) and
Theorem 6.1, stated there for the fractional control system (6.1); this statement is for (6.1)
with the tempered derivatives replaced by the effective rates (5.42). -/
theorem_wanted exists_optimal_control (P : Params) (hP : P.Valid) (W : CostWeights)
    (hW : W.Valid) (cm T : ℝ) (hcm : 0 < cm) (hT : 0 < T) (x₀ : Fin 5 → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    ∃ (ψ ζ κ : ℝ → ℝ) (x : ℝ → Fin 5 → ℝ), IsControl T ψ ∧ IsControl T ζ ∧ IsControl T κ ∧
      IsControlledState P cm T ψ ζ κ x₀ x ∧
      ∀ (ψ' ζ' κ' : ℝ → ℝ) (x' : ℝ → Fin 5 → ℝ), IsControl T ψ' → IsControl T ζ' →
        IsControl T κ' → IsControlledState P cm T ψ' ζ' κ' x₀ x' →
        cost P W T ψ ζ κ x ≤ cost P W T ψ' ζ' κ' x'

end WantedExt.Biology.FractionalOrderDengueWanted
