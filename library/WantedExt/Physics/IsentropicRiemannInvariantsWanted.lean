/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Riemann invariants of plane isentropic flow -/

open Set

namespace WantedExt.Physics

/-- **Riemann invariants of an isentropic gas.** Let `Ω` be an open set in the `(x, t)`
plane. The velocity `u` and density `ρ` are C¹ on `Ω`, and `ρ` takes values in an open
interval `I` of positive reals. The pressure `p` at fixed entropy is C¹ on `I` with `p' > 0`
there. Assume the Euler equations `ρₜ + (ρu)ₓ = 0` and `uₜ + u uₓ = −(p(ρ))ₓ / ρ` throughout
`Ω`, with no viscosity, heat transfer or body force.

Fix a reference density `ρ₀ ∈ I` and a sign `σ = 1` or `σ = −1`. Write `c(r) = √(p'(r))`
for the sound speed and `Q(r)` for the oriented integral of `c(s) / s` from `ρ₀` to `r`.
Let `X` be C¹ on a time interval `T`. For every `t ∈ T`, suppose `(X(t), t) ∈ Ω` and the
derivative of `X` within `T` is `u + σ c(ρ)` evaluated at `(X(t), t)`. Then the invariant
`J = u + σ Q(ρ)` satisfies `J(X(a), a) = J(X(b), b)` for every `a, b ∈ T`.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Dover, 1945, Art. 282, (1)–(8),
p. 482)][lamb1945hydrodynamics] (not read; unverified).

Source: [D. Tong, *Fluid Mechanics* (Cambridge lecture notes, 10 June 2026, §§4.5–4.5.1,
(4.78)–(4.85) and discussion after (4.85), pp. 158–161)][tong2026fluids] (not read; unverified). -/
theorem_wanted riemannInvariant_eq_of_isentropicEuler
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (u ρ : ℝ × ℝ → ℝ)
    (hu : ContDiffOn ℝ 1 u Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected) (hpos : I ⊆ Ioi 0)
    (hρI : MapsTo ρ Ω I) (p : ℝ → ℝ) (hp : ContDiffOn ℝ 1 p I)
    (hp' : ∀ r ∈ I, 0 < deriv p r)
    (hmass : ∀ x t : ℝ, (x, t) ∈ Ω →
      deriv (fun τ ↦ ρ (x, τ)) t + deriv (fun y ↦ ρ (y, t) * u (y, t)) x = 0)
    (hmom : ∀ x t : ℝ, (x, t) ∈ Ω →
      deriv (fun τ ↦ u (x, τ)) t + u (x, t) * deriv (fun y ↦ u (y, t)) x =
        -(deriv (fun y ↦ p (ρ (y, t))) x) / ρ (x, t))
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ I) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (T : Set ℝ) (hT : T.OrdConnected) (X : ℝ → ℝ) (hX : ContDiffOn ℝ 1 X T)
    (hpath : MapsTo (fun t ↦ (X t, t)) T Ω) :
    let c (r : ℝ) := Real.sqrt (deriv p r)
    let Q (r : ℝ) := ∫ s in ρ₀..r, c s / s
    let J (z : ℝ × ℝ) := u z + σ * Q (ρ z)
    (∀ t ∈ T, HasDerivWithinAt X (u (X t, t) + σ * c (ρ (X t, t))) T t) →
      ∀ a ∈ T, ∀ b ∈ T, J (X a, a) = J (X b, b)

end WantedExt.Physics
