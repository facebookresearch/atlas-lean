/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ViscositySolution.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The SIR eradication-time problem

Hynd, Ikpe and Pendleton (2021) control the SIR system by a vaccination rate `r(t) ∈ [0, 1]`
that removes susceptibles,

  `S' = -β S I - r S`,
  `I' = β S I - γ I`,

with `β, γ > 0`, and minimize the *eradication time*: the infimum of the positive times `t` at which
the infected level `I` equals a threshold `μ > 0`, zero if there is no such time, from initial data
`S(0) = x ≥ 0`, `I(0) = y ≥ μ`.

## Main definitions

* `Params`, `Params.Positive`: the rates `β`, `γ` and the threshold `μ`, all positive.
* `IsAdmissible`: the vaccination rates, measurable with values in `[0, 1]` at every `t ≥ 0`.
* `IsSolution`, `trajectory`: solutions of the controlled system on `[0, ∞)`, in integrated
  form, and a chosen solution for each control and initial datum.
* `eradicationTime`, `valueFunction`: the eradication time `u^r(x, y)` of a control and its
  infimum `u(x, y)` over admissible controls.
* `domain`, `openDomain`: the quarter-planes `[0, ∞) × [μ, ∞)` and `(0, ∞) × (μ, ∞)`.
* `hamiltonian`: the Hamilton–Jacobi–Bellman equation
  `β x y ∂ₓu + x (∂ₓu)⁺ + (γ - β x) y ∂ᵧu = 1`, written as `F(p, u, Du) = 0` for
  `MathlibExt.Analysis.ViscositySolution`.
* `SatisfiesBoundaryConditions`: the three boundary conditions of the value function.

## References

* R. Hynd, D. Ikpe and T. Pendleton, "An eradication time problem for the SIR model",
  J. Differential Equations 303 (2021) 214–252, <https://doi.org/10.1016/j.jde.2021.09.001>;
  arXiv:2008.12744v2, Sections 1.1 and 1.2, Lemma 2.1, Theorem 2.5 and Section 3 (numbering as
  in the arXiv version).
-/

@[expose] public section

open Set MeasureTheory

namespace Domains.Biology.Epidemiology.SIREradicationTime

/-- **Parameters of the SIR eradication-time problem.** The infection rate `β`, the recovery
rate `γ` and the eradication threshold `μ` for the infected level.

Source: Hynd, Ikpe and Pendleton (2021), Section 1. -/
structure Params where
  /-- Infection rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Eradication threshold for the infected level. -/
  μ : ℝ

namespace Params

/-- **Positive parameters.** `β > 0`, `γ > 0` and `μ > 0`.

Source: Hynd, Ikpe and Pendleton (2021), Section 1. -/
structure Positive (P : Params) : Prop where
  β_pos : 0 < P.β
  γ_pos : 0 < P.γ
  μ_pos : 0 < P.μ

end Params

/-- **Admissible vaccination rates.** A rate `r : ℝ → ℝ` is admissible when it is measurable and
`0 ≤ r t ≤ 1` for every `t ≥ 0`; only its values on `[0, ∞)` enter the model.

The source takes the classes `r ∈ L^∞([0, ∞))` with `0 ≤ r ≤ 1` almost everywhere. Every such
class has a measurable representative with values in `[0, 1]` everywhere, and solutions depend
on `r` only through its class, so both choices give the same eradication times.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.1, the set `𝒜`. -/
def IsAdmissible (r : ℝ → ℝ) : Prop :=
  Measurable r ∧ ∀ t, 0 ≤ t → r t ∈ Icc (0 : ℝ) 1

/-- **Solutions of the controlled SIR system.** `z = (S, I) : ℝ → ℝ × ℝ` solves the system
`S' = -β S I - r S`, `I' = β S I - γ I` on `[0, ∞)` with `S(0) = x`, `I(0) = y` when it is
continuous on `[0, ∞)` and, for every `t ≥ 0`,
`S(t) = x - ∫₀ᵗ (β S I + r S)` and `I(t) = y + ∫₀ᵗ (β S I - γ I)`.

Only the values of `z` on `[0, ∞)` are constrained. For a bounded measurable `r` this is the
source's notion: an `(S, I)` that is locally absolutely continuous on `[0, ∞)` and
satisfies the system almost everywhere (Carathéodory solutions).

Source: Hynd, Ikpe and Pendleton (2021), Section 1.1, the controlled SIR system, and Lemma 2.1
with its proof. -/
def IsSolution (P : Params) (r : ℝ → ℝ) (x y : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn z (Ici 0) ∧ ∀ t, 0 ≤ t →
    (z t).1 = x - ∫ s in (0 : ℝ)..t, (P.β * (z s).1 * (z s).2 + r s * (z s).1) ∧
    (z t).2 = y + ∫ s in (0 : ℝ)..t, (P.β * (z s).1 * (z s).2 - P.γ * (z s).2)

/-- **The trajectory of a control.** `trajectory P r x y` is a solution of the controlled system
with control `r` and initial datum `(x, y)` (`IsSolution`), chosen by `Classical.epsilon`; when
no solution exists it is an arbitrary function. For positive parameters, an admissible control and
`x, y ≥ 0` a solution exists and is unique on `[0, ∞)` (Hynd, Ikpe and Pendleton, Lemma 2.1), and
then this is it on `[0, ∞)`.

Source: Hynd, Ikpe and Pendleton (2021), the solution `(S^r, I^r)` of Lemma 2.1. -/
noncomputable def trajectory (P : Params) (r : ℝ → ℝ) (x y : ℝ) : ℝ → ℝ × ℝ :=
  Classical.epsilon (IsSolution P r x y)

/-- **Eradication time of a control.** For a control `r` and initial datum `p = (x, y)`,
`eradicationTime P r p` is `inf {t > 0 : I^r(t) = μ}`, where `I^r` is the second coordinate of
`trajectory P r x y`.

For positive parameters and an admissible control, with `x ≥ 0` and `y ≥ μ`, the set is empty
exactly when `y = μ` and `β x ≤ γ`, because `I^r` then
drops below `μ` at once and does not return to it. On an empty set the infimum is `0` by the
convention `sInf ∅ = 0` on `ℝ`; that is the value `u^r(x, μ) = 0` the source assigns there.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2, the eradication time function `u^r`. -/
noncomputable def eradicationTime (P : Params) (r : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ (trajectory P r p.1 p.2 t).2 = P.μ}

/-- **Value function of the eradication-time problem.** `valueFunction P p` is the infimum of
`eradicationTime P r p` over the admissible controls `r` (`IsAdmissible`).

The source writes a minimum; that it is attained is a theorem
(Hynd, Ikpe and Pendleton, Theorem 2.5).

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2 and the start of Section 3. -/
noncomputable def valueFunction (P : Params) (p : ℝ × ℝ) : ℝ :=
  sInf ((fun r => eradicationTime P r p) '' {r | IsAdmissible r})

/-- **Closed quarter-plane of initial data.** The initial data `(x, y)` with `x ≥ 0` and
`y ≥ μ`.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2. -/
def domain (P : Params) : Set (ℝ × ℝ) :=
  Ici 0 ×ˢ Ici P.μ

/-- **Open quarter-plane.** The set `(0, ∞) × (μ, ∞)` in which, for positive
parameters, the value function is a viscosity solution of the Hamilton–Jacobi–Bellman equation.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2. -/
def openDomain (P : Params) : Set (ℝ × ℝ) :=
  Ioi 0 ×ˢ Ioi P.μ

/-- **Hamilton–Jacobi–Bellman equation of the eradication-time problem.** At a point
`p = (x, y)` and a gradient `q`, a continuous linear functional on `ℝ × ℝ` with partial
derivatives `∂ₓ = q (1, 0)` and `∂ᵧ = q (0, 1)`, the equation
`β x y ∂ₓ + x (∂ₓ)⁺ + (γ - β x) y ∂ᵧ = 1` is written as
`hamiltonian P p v q = β x y ∂ₓ + x max(∂ₓ, 0) + (γ - β x) y ∂ᵧ - 1 = 0`. It does not involve
the value `v`.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2, the HJB equation. -/
noncomputable def hamiltonian (P : Params) : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) → ℝ :=
  fun p _ q => P.β * p.1 * p.2 * q (1, 0) + p.1 * max (q (1, 0)) 0 +
    (P.γ - P.β * p.1) * p.2 * q (0, 1) - 1

/-- **Boundary conditions of the value function.** A function `w` on the closed quarter-plane
satisfies them when
1. `w(x, μ) = 0` for `0 ≤ x ≤ γ / β`;
2. `w(0, y) = log(y / μ) / γ` for `y ≥ μ`;
3. `w(x, y) → ∞` as `x + y → ∞` in the closed quarter-plane: for every `M` there is `N` with
   `w(x, y) ≥ M` whenever `x ≥ 0`, `y ≥ μ` and `x + y ≥ N`.

Source: Hynd, Ikpe and Pendleton (2021), Section 1.2, the three conditions before Theorem 1.2. -/
def SatisfiesBoundaryConditions (P : Params) (w : ℝ × ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 (P.γ / P.β), w (x, P.μ) = 0) ∧
    (∀ y, P.μ ≤ y → w (0, y) = Real.log (y / P.μ) / P.γ) ∧
    ∀ M : ℝ, ∃ N : ℝ, ∀ p ∈ domain P, N ≤ p.1 + p.2 → M ≤ w p

end Domains.Biology.Epidemiology.SIREradicationTime
