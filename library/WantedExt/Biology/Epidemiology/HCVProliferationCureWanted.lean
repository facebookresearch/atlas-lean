/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Wanted: reproduction number and stability of the HCV model with proliferation and cure

Healthy hepatocytes `T`, infected hepatocytes `I` and free virions `V` of hepatitis C virus evolve
under therapy by

`T' = s + r_T T (1 - (T + I) / T_max) - d_T T - (1 - η) β V T + q I`,
`I' = r_I I (1 - (T + I) / T_max) + (1 - η) β V T - d_I I - q I`,
`V' = (1 - ε) p I - c V`

(`Params.field`), with logistic proliferation of both cell types, non-cytolytic cure at rate `q`,
and drug efficacies `η` (blocking infection) and `ε` (blocking production). The statement
`Params.reproduction_number_and_stability` gives well-posedness and an invariant region, the
infection-free equilibrium `(T⁰, 0, 0)` (`Params.uninfectedLevel`) and the basic reproduction
number `R₀` (`Params.R0`), the existence of a unique infected equilibrium exactly when `R₀ > 1`
and the local stability of both equilibria, and their global stability under further
conditions.

## References

* A. Nangue, C. Fokoue and R. Poumeni, *Mathematical analysis of an extended cellular model of
  the hepatitis C virus infection with non-cytolytic process*, arXiv:1905.02561v1 (2019),
  system (4), Theorems 2.1–2.4,
  Propositions 2.6 and 2.8, Theorems 3.1, 3.14, 3.15, 3.18, 3.20 and 3.21.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.Epidemiology.HCVProliferationCureWanted

/-- **Parameters of the HCV model with hepatocyte proliferation and cure.** The supply rate `s`
of healthy hepatocytes, the proliferation rates `r_T` and `r_I` of healthy and infected
hepatocytes, the liver capacity `T_max`, the death rates `d_T` and `d_I`, the cure rate `q ≥ 0`,
the infection rate `β`, the virion production rate `p`, the virion clearance rate `c`, and the
drug efficacies `η` (blocking new infections) and `ε` (blocking virion production), with
`0 ≤ η, ε < 1`. The other rates are positive, and the source's standing assumptions `r_I ≤ r_T`
(infected cells proliferate no faster), `s ≤ d_T T_max` (the uninfected liver does not grow past
its capacity) and `d_T ≤ d_I` (infected cells turn over faster) hold.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Section 2.2, system (4)
and its three assumptions. -/
structure Params where
  /-- The supply rate `s` of healthy hepatocytes. -/
  s : ℝ
  /-- The proliferation rate `r_T` of healthy hepatocytes. -/
  rT : ℝ
  /-- The proliferation rate `r_I` of infected hepatocytes. -/
  rI : ℝ
  /-- The liver capacity `T_max`. -/
  Tmax : ℝ
  /-- The death rate `d_T` of healthy hepatocytes. -/
  dT : ℝ
  /-- The death rate `d_I` of infected hepatocytes. -/
  dI : ℝ
  /-- The non-cytolytic cure rate `q` of infected hepatocytes. -/
  q : ℝ
  /-- The infection rate `β`. -/
  β : ℝ
  /-- The virion production rate `p`. -/
  p : ℝ
  /-- The virion clearance rate `c`. -/
  c : ℝ
  /-- The efficacy `η` of the drug blocking new infections. -/
  η : ℝ
  /-- The efficacy `ε` of the drug blocking virion production. -/
  ε : ℝ
  s_pos : 0 < s
  rT_pos : 0 < rT
  rI_pos : 0 < rI
  Tmax_pos : 0 < Tmax
  dT_pos : 0 < dT
  dI_pos : 0 < dI
  q_nonneg : 0 ≤ q
  β_pos : 0 < β
  p_pos : 0 < p
  c_pos : 0 < c
  η_nonneg : 0 ≤ η
  η_lt_one : η < 1
  ε_nonneg : 0 ≤ ε
  ε_lt_one : ε < 1
  rI_le_rT : rI ≤ rT
  s_le : s ≤ dT * Tmax
  dT_le_dI : dT ≤ dI

namespace Params

variable (P : Params)

/-- **The HCV model with hepatocyte proliferation and cure.** The right-hand side of
`T' = s + r_T T (1 - (T + I) / T_max) - d_T T - (1 - η) β V T + q I`,
`I' = r_I I (1 - (T + I) / T_max) + (1 - η) β V T - d_I I - q I`, `V' = (1 - ε) p I - c V` at
the state `x = (T, I, V)` (`x 0 = T`, `x 1 = I`, `x 2 = V`).

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), system (4), with the
sign of the infection term in the `I` equation as in its Equation (7). -/
noncomputable def field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.s + P.rT * x 0 * (1 - (x 0 + x 1) / P.Tmax) - P.dT * x 0 - (1 - P.η) * P.β * x 2 * x 0 +
      P.q * x 1,
    P.rI * x 1 * (1 - (x 0 + x 1) / P.Tmax) + (1 - P.η) * P.β * x 2 * x 0 - P.dI * x 1 -
      P.q * x 1,
    (1 - P.ε) * P.p * x 1 - P.c * x 2]

/-- **Healthy hepatocytes at the infection-free equilibrium.**
`T⁰ = T_max / (2 r_T) · (r_T - d_T + √((r_T - d_T)² + 4 r_T s / T_max))`, the positive root of
`s + (r_T - d_T) T - r_T T² / T_max`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Proposition 2.6. -/
noncomputable def uninfectedLevel : ℝ :=
  P.Tmax / (2 * P.rT) * (P.rT - P.dT + √((P.rT - P.dT) ^ 2 + 4 * P.rT * P.s / P.Tmax))

/-- **Bound on the total hepatocyte population.**
`T̃₀ = T_max / (2 r_I) · (r_T - d_T + √((r_T - d_T)² + 4 r_I s / T_max))`, the positive root of
`s + (r_T - d_T) N - r_I N² / T_max`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Theorems 2.4 and 3.1. -/
noncomputable def totalBound : ℝ :=
  P.Tmax / (2 * P.rI) * (P.rT - P.dT + √((P.rT - P.dT) ^ 2 + 4 * P.rI * P.s / P.Tmax))

/-- **Basic reproduction number.**
`R₀ = r_I / (d_I + q) · (1 - T⁰ / T_max) + (1 - θ) β p T⁰ / (c (d_I + q))`, where
`1 - θ = (1 - ε)(1 - η)` and `T⁰ = uninfectedLevel`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Proposition 2.8,
Equation (12). -/
noncomputable def R0 : ℝ :=
  P.rI / (P.dI + P.q) * (1 - P.uninfectedLevel / P.Tmax) +
    (1 - P.ε) * (1 - P.η) * P.β * P.p * P.uninfectedLevel / (P.c * (P.dI + P.q))

/-- **The nonnegative orthant.** The states `(T, I, V)` with `T, I, V ≥ 0`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Section 3.1; its use as
the domain of the stability notions is a choice made here (the invariant region of Theorem 3.1
lies in it). -/
def orthant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- **Lyapunov stability relative to the nonnegative orthant.** For every `κ > 0` there is
`r > 0` such that every forward solution of the model starting in the nonnegative orthant within
`r` of `xs` stays within `κ` of `xs` for all `t ≥ 0` (sup norm on `ℝ³`).

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Sections 3.4 and 3.5
(local and global stability of the equilibria); stating it relative to the nonnegative orthant
is a choice made here. -/
def IsStable (xs : Fin 3 → ℝ) : Prop :=
  ∀ κ > 0, ∃ r > 0, ∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution P.field x →
    x 0 ∈ orthant → ‖x 0 - xs‖ < r → ∀ t, 0 ≤ t → ‖x t - xs‖ < κ

/-- **Local asymptotic stability relative to the nonnegative orthant.** `xs` is Lyapunov stable
relative to the nonnegative orthant (`IsStable`), and there is `r > 0` such that every forward
solution of the model starting in the nonnegative orthant within `r` of `xs` converges to `xs`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Section 3.4 (local
stability of the equilibria); stating it relative to the nonnegative orthant is a choice made
here. -/
def IsLocallyAsymptoticallyStable (xs : Fin 3 → ℝ) : Prop :=
  P.IsStable xs ∧ ∃ r > 0, ∀ x : ℝ → Fin 3 → ℝ,
    MathlibExt.Analysis.ODE.IsForwardSolution P.field x → x 0 ∈ orthant → ‖x 0 - xs‖ < r →
      Tendsto x atTop (𝓝 xs)

/-- **Global asymptotic stability for positive data.** `xs` is Lyapunov stable relative to the
nonnegative orthant (`IsStable`), and every forward solution of the model with `T(0), I(0),
V(0) > 0` converges to `xs`.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Section 3.5 (global
stability, with Lyapunov functions defined for `T, I, V > 0`); stating the stability part
relative to the nonnegative orthant is a choice made here. -/
def IsGloballyAsymptoticallyStable (xs : Fin 3 → ℝ) : Prop :=
  P.IsStable xs ∧ ∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution P.field x →
    (∀ i, 0 < x 0 i) → Tendsto x atTop (𝓝 xs)

/-- **Infected equilibria.** The states `(T, I, V)` with `T, V ≥ 0` and `I > 0` at which the
model's right-hand side vanishes.

Source: A. Nangue, C. Fokoue and R. Poumeni, arXiv:1905.02561v1 (2019), Theorem 3.14. -/
def infectedEquilibria : Set (Fin 3 → ℝ) :=
  {x | P.field x = 0 ∧ 0 ≤ x 0 ∧ 0 < x 1 ∧ 0 ≤ x 2}

/-- **Reproduction number and stability of the HCV model with hepatocyte proliferation and
cure.** For the parameters of `Params` (`s, r_T, r_I, T_max, d_T, d_I, β, p, c > 0`, `q ≥ 0`,
`0 ≤ η, ε < 1`, `r_I ≤ r_T`, `s ≤ d_T T_max`, `d_T ≤ d_I`), with `δ = d_I + q`,
`T⁰ = uninfectedLevel`, `T̃₀ = totalBound`, `R₀ = R0`, and stability notions relative to the
nonnegative orthant (`IsStable`, `IsLocallyAsymptoticallyStable`,
`IsGloballyAsymptoticallyStable`); a forward solution solves the model at every `t ≥ 0`:

* (well-posedness) every positive initial state `(T₀, I₀, V₀)` starts a forward solution; every
  forward solution with positive initial state stays positive and is bounded on `[0, ∞)`;
* (invariant region) every forward solution with positive initial state and
  `T(0) + I(0) ≤ T̃₀` has `T(t) + I(t) ≤ T̃₀` and `V(t) ≤ max (V(0), (1 - ε) p T̃₀ / c)` for all
  `t ≥ 0`;
* (total population) at every state with `T, I ≥ 0`,
  `T' + I' ≤ s + (r_T - d_T)(T + I) - r_I (T + I)² / T_max`;
* (infection-free equilibrium) `(T⁰, 0, 0)` is an equilibrium;
* (infected equilibrium) if `R₀ > 1` there is exactly one infected equilibrium (an equilibrium
  with `T, V ≥ 0` and `I > 0`), and if `R₀ ≤ 1` there is none;
* (local stability of `E⁰`) `(T⁰, 0, 0)` is locally asymptotically stable if `R₀ ≤ 1` and not
  Lyapunov stable if `R₀ > 1`;
* (local stability of `E*`) if `R₀ > 1` and `E*` is an infected equilibrium, write the
  characteristic polynomial of the Jacobian matrix of the model at `E*` as
  `λ³ + A₁ λ² + A₂ λ + A₃` and put `Δ₂ = A₁ A₂ - A₃`; then `E*` is locally asymptotically stable
  if `A₁ > 0`, `A₃ > 0` and `Δ₂ > 0`, and not Lyapunov stable if `Δ₂ < 0`;
* (global stability of `E⁰`) `(T⁰, 0, 0)` is globally asymptotically stable if `R₀ < 1 - q / δ`;
* (global stability of `E*`) if `r_I = r_T`, `s = d_T T_max` and `δ = d_T`, every infected
  equilibrium is globally asymptotically stable.

The source's Theorem 3.18 states the stability of `E*` under `Δ₂ > 0` alone; it is stated here
with `A₁ > 0` and `A₃ > 0`, which the Routh–Hurwitz criterion needs. The source's proof of
Theorem 3.15 covers `R₀ < 1`; it does not prove the case `R₀ = 1`. The standing assumptions
`0 ≤ η, ε < 1` are the source's (Section 2.2).

Source: A. Nangue, C. Fokoue and R. Poumeni, *Mathematical analysis of an extended cellular model
of the hepatitis C virus infection with non-cytolytic process*, arXiv:1905.02561v1 (2019),
Theorems 2.1–2.4 and 3.1,
Propositions 2.6 and 2.8, Theorems 3.14, 3.15, 3.18, 3.20 and 3.21. -/
theorem_wanted reproduction_number_and_stability :
    (∀ x₀ : Fin 3 → ℝ, (∀ i, 0 < x₀ i) → ∃ x : ℝ → Fin 3 → ℝ,
      MathlibExt.Analysis.ODE.IsForwardSolution P.field x ∧ x 0 = x₀) ∧
    (∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution P.field x →
      (∀ i, 0 < x 0 i) → (∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧ ∃ M, ∀ t, 0 ≤ t → ‖x t‖ ≤ M) ∧
    (∀ x : ℝ → Fin 3 → ℝ, MathlibExt.Analysis.ODE.IsForwardSolution P.field x →
      (∀ i, 0 < x 0 i) → x 0 0 + x 0 1 ≤ P.totalBound → ∀ t, 0 ≤ t →
        x t 0 + x t 1 ≤ P.totalBound ∧ x t 2 ≤ max (x 0 2) ((1 - P.ε) * P.p * P.totalBound / P.c)) ∧
    (∀ x : Fin 3 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      P.field x 0 + P.field x 1 ≤
        P.s + (P.rT - P.dT) * (x 0 + x 1) - P.rI / P.Tmax * (x 0 + x 1) ^ 2) ∧
    P.field ![P.uninfectedLevel, 0, 0] = 0 ∧
    (1 < P.R0 → ∃! x, x ∈ P.infectedEquilibria) ∧
    (P.R0 ≤ 1 → P.infectedEquilibria = ∅) ∧
    (P.R0 ≤ 1 → P.IsLocallyAsymptoticallyStable ![P.uninfectedLevel, 0, 0]) ∧
    (1 < P.R0 → ¬ P.IsStable ![P.uninfectedLevel, 0, 0]) ∧
    (1 < P.R0 → ∀ xs ∈ P.infectedEquilibria,
      let A := (LinearMap.toMatrix' (fderiv ℝ P.field xs :
        (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))).charpoly
      (0 < A.coeff 2 → 0 < A.coeff 0 → 0 < A.coeff 2 * A.coeff 1 - A.coeff 0 →
        P.IsLocallyAsymptoticallyStable xs) ∧
      (A.coeff 2 * A.coeff 1 - A.coeff 0 < 0 → ¬ P.IsStable xs)) ∧
    (P.R0 < 1 - P.q / (P.dI + P.q) →
      P.IsGloballyAsymptoticallyStable ![P.uninfectedLevel, 0, 0]) ∧
    (P.rI = P.rT → P.s = P.dT * P.Tmax → P.dI + P.q = P.dT →
      ∀ xs ∈ P.infectedEquilibria, P.IsGloballyAsymptoticallyStable xs)

end Params

end WantedExt.Biology.Epidemiology.HCVProliferationCureWanted
