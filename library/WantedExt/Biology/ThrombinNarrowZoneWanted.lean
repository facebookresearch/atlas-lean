/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Narrow reaction zone estimate for the one-equation thrombin model -/

@[expose] public section

namespace WantedExt.Biology.ThrombinNarrowZoneWanted

open Filter Topology

/-- The reaction term `reaction n b σ w = b * w ^ n * (1 - w) - σ * w` of the scalar model `∂ₜ u = D
Δu + reaction n b σ u`. In the dimensionless one-equation thrombin model of Galochkina, Bouchnita,
Kurbatova and Volpert (2016, eq. (22)-(23)), `n = 3`, `σ = 1` and `b = M₁ M₂ M₃`, a product of that
model's dimensionless rate groups. -/
def reaction (n : ℕ) (b σ w : ℝ) : ℝ :=
  b * w ^ n * (1 - w) - σ * w

/-- `IsTravellingWave n b σ D wStar c w`: the profile `w` is twice continuously differentiable,
satisfies `D * w'' + c * w' + reaction n b σ w = 0` on the whole line, and tends to `wStar` at `-∞`
and to `0` at `+∞` (the profile equation of a travelling wave `u(x,t) = w(x - ct)` of `∂ₜ u = D Δu +
reaction n b σ u` from `wStar` to zero). -/
def IsTravellingWave (n : ℕ) (b σ D wStar c : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧
    (∀ x, D * deriv (deriv w) x + c * deriv w x + reaction n b σ (w x) = 0) ∧
    Tendsto w atBot (𝓝 wStar) ∧ Tendsto w atTop (𝓝 0)

/-- `decayRate D σ c = (-c - √(c ^ 2 + 4 * D * σ)) / (2 * D)`; for `D > 0` and `σ > 0` it is the
root with the minus sign of `D * r ^ 2 + c * r - σ = 0`, the characteristic equation of the linear
equation `D * w'' + c * w' - σ * w = 0` ahead of the front. -/
noncomputable def decayRate (D σ c : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 + 4 * D * σ)) / (2 * D)

/-- `aheadProfile D σ wStar c x = wStar * exp (decayRate D σ c * x)`, the exponential branch ahead
of the concentrated reaction. -/
noncomputable def aheadProfile (D σ wStar c x : ℝ) : ℝ :=
  wStar * Real.exp (decayRate D σ c * x)

/-- `behindProfile wStar x = wStar`, the constant branch behind the concentrated reaction. -/
def behindProfile (wStar : ℝ) (_x : ℝ) : ℝ := wStar

/-- The narrow reaction zone profile in the moving frame: `narrowProfile D σ wStar c x` is
`behindProfile wStar x` for `x ≤ 0` and `aheadProfile D σ wStar c x` for `x > 0`; both branches
equal `wStar` at the origin. -/
noncomputable def narrowProfile (D σ wStar c x : ℝ) : ℝ :=
  if x ≤ 0 then behindProfile wStar x else aheadProfile D σ wStar c x

/-- Narrow reaction zone construction and its unique signed approximate speed for
`∂ₜ u = D Δu + b uⁿ(1-u) - σu`, with an integer `n ≥ 2` and `b, σ, D > 0`. The upper equilibrium
lies in `(0,1)` and is the
largest positive equilibrium there. Strict stability is expressed by
`(n - 1) / n < wStar`, excluding the double-root threshold, as required by the
bistable setting. The linear branches solve `D w'' + c w' = 0` behind the front
and `D w'' + c w' - σw = 0` ahead, with the prescribed end states. Their one-sided
slopes impose the derivative-square jump. Its normalized reaction integral is
`A = 4bD(wStar^(n-1)/(n+1) - wStar^n/(n+2)) > 0`; the jump is equivalent to
`c² + c√(c²+4Dσ) + 2Dσ = A`, and hence to
`c = (A - 2Dσ)/√(2A)`. No positive-speed restriction is imposed.

This is an approximate construction, not a claim that `narrowProfile` satisfies
`IsTravellingWave` for the nonlinear equation. The specialization to dimensionless
thrombin has `n = 3`, `σ = 1`, and `b = M₁ M₂ M₃`. The source's numerical
underestimation, improved accuracy as `n` grows (reported accurate for `n ≥ 3`),
and order-of-magnitude experimental agreement are empirical remarks, with no
quantitative error bound asserted here.

Sources: Tatiana Galochkina, Anass Bouchnita, Polina Kurbatova and Vitaly Volpert,
"Reaction-diffusion waves of blood coagulation" (2016), Section 5 and Appendix B,
https://doi.org/10.48550/arXiv.1604.07635;
Ya. B. Zeldovich and D. A. Frank-Kamenetskii, "A theory of thermal propagation of
flame", Acta Physicochimica URSS 9 (1938). -/
public theorem_wanted narrow_reaction_zone_speed
    (n : ℕ) (hn : 2 ≤ n) (b σ D wStar : ℝ)
    (hb : 0 < b) (hσ : 0 < σ) (hD : 0 < D)
    (hwStar : wStar ∈ Set.Ioo 0 1)
    (hequilibrium : b * wStar ^ (n - 1) * (1 - wStar) = σ)
    (hlargest : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      b * w ^ (n - 1) * (1 - w) = σ → w ≤ wStar)
    (hstable : ((n : ℝ) - 1) / n < wStar) :
    let I := ∫ w in (0 : ℝ)..wStar, b * w ^ n * (1 - w)
    let A := 4 * b * D *
      (wStar ^ (n - 1) / ((n : ℝ) + 1) - wStar ^ n / ((n : ℝ) + 2))
    let c₁ := (A - 2 * D * σ) / Real.sqrt (2 * A)
    reaction n b σ 0 = 0 ∧ reaction n b σ wStar = 0 ∧
    deriv (reaction n b σ) 0 < 0 ∧ deriv (reaction n b σ) wStar < 0 ∧
    I = b * (wStar ^ (n + 1) / ((n : ℝ) + 1) -
      wStar ^ (n + 2) / ((n : ℝ) + 2)) ∧
    A = (4 * D / wStar ^ 2) * I ∧ 0 < A ∧
    (∀ c : ℝ,
      let r := decayRate D σ c
      let wAhead := aheadProfile D σ wStar c
      let wBehind := behindProfile wStar
      let w := narrowProfile D σ wStar c
      r < 0 ∧
      (∀ x, HasDerivAt wAhead (r * wAhead x) x ∧
        HasDerivAt (deriv wAhead) (r ^ 2 * wAhead x) x) ∧
      (∀ x, HasDerivAt wBehind 0 x ∧ HasDerivAt (deriv wBehind) 0 x) ∧
      (∀ x > 0, D * deriv (deriv wAhead) x + c * deriv wAhead x - σ * wAhead x = 0) ∧
      (∀ x < 0, D * deriv (deriv wBehind) x + c * deriv wBehind x = 0) ∧
      wAhead 0 = wStar ∧ wBehind 0 = wStar ∧
      Continuous w ∧ Antitone w ∧
      Tendsto w atBot (𝓝 wStar) ∧ Tendsto w atTop (𝓝 0) ∧
      Tendsto (deriv w) (𝓝[>] 0) (𝓝 (wStar * r)) ∧
      Tendsto (deriv w) (𝓝[<] 0) (𝓝 0) ∧
      ((deriv wAhead 0) ^ 2 - (deriv wBehind 0) ^ 2 = (2 / D) * I ↔
        c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A) ∧
      (c ^ 2 + c * Real.sqrt (c ^ 2 + 4 * D * σ) + 2 * D * σ = A ↔ c = c₁)) ∧
    (∃! c : ℝ, (deriv (aheadProfile D σ wStar c) 0) ^ 2 -
      (deriv (behindProfile wStar) 0) ^ 2 = (2 / D) * I) ∧
    (∀ M₁ M₂ M₃ : ℝ, n = 3 → σ = 1 → b = M₁ * M₂ * M₃ →
      let A₃ := 4 * (M₁ * M₂ * M₃) * D * (wStar ^ 2 / 4 - wStar ^ 3 / 5)
      A = A₃ ∧ c₁ = (A₃ - 2 * D) / Real.sqrt (2 * A₃))

end WantedExt.Biology.ThrombinNarrowZoneWanted
