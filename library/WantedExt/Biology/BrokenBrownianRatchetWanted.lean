/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.BrokenBrownianRatchet
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import WantedExt.Probability.KPZFixedPointWanted

/-!
# Speed of broken Brownian ratchets

The two speed statements use the graphical models of protein translocation. In Model I the
scaling compares both pathwise limits under a common realization, not limits of expectations.
Model II uses a solution of a boundary value problem, without assuming or claiming uniqueness.
-/

open Filter MeasureTheory Set
open scoped NNReal Topology
open MathlibExt.Probability.KPZFixedPointWanted (airy)

namespace Biology.BrokenBrownianRatchet

universe u

/-- **Positive speed bounds and scaling in Model I.** For each binding rate `γ > 0` there
is a finite upper bound `C` independent of the dissociation rate `δ ≥ 0`. For each such `δ`
there is a lower bound `0 < c ≤ C`. For every Model I ratchet `(X,R)` starting at `(x₀,0)`,
`x₀ ≥ 0`, the liminf and limsup of `X t / t` as `t → ∞` lie almost surely between `c` and `C`.
The limits are taken in the extended reals to include unbounded paths before imposing bounds.

The scaling is stated by coupling: there is a Model I ratchet `(Y,S)` on the same probability
space, with rates `1` and `δ / γ^(2/3)` and initial position `γ^(1/3) x₀`, for which both limits
for `X` are almost surely `γ^(1/3)` times their counterparts for `Y`. The initial position is
expressed in the rescaled space units. This does not compare independent samples or assert
that the liminf equals the limsup.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (Theorem 2.1, p. 5, and §3.1, Proposition 3.1 and its
space-time rescaling for zero initial position, p. 10)][depperschmidt2011ratchet]. -/
public theorem_wanted modelI_speed :
    ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, ∀ δ : ℝ, 0 ≤ δ → ∃ c : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ {Ω : Type u} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
        (x₀ : ℝ) (X R : ℝ≥0 → Ω → ℝ), IsModelI γ δ x₀ X R P →
        let lo := fun x : ℝ≥0 → ℝ ↦ liminf (fun t ↦ ((x t / (t : ℝ) : ℝ) : EReal)) atTop
        let hi := fun x : ℝ≥0 → ℝ ↦ limsup (fun t ↦ ((x t / (t : ℝ) : ℝ) : EReal)) atTop
        let a := γ ^ (1 / 3 : ℝ)
        ∃ Y S : ℝ≥0 → Ω → ℝ, IsModelI 1 (δ / γ ^ (2 / 3 : ℝ)) (a * x₀) Y S P ∧
          ∀ᵐ ω ∂P, (c : EReal) ≤ lo (X · ω) ∧ lo (X · ω) ≤ hi (X · ω) ∧
            hi (X · ω) ≤ (C : EReal) ∧ lo (X · ω) = (a : EReal) * lo (Y · ω) ∧
            hi (X · ω) = (a : EReal) * hi (Y · ω)

/-- **Speed in Model II.** For the equilibrium approximation with rates `γ > 0` and `δ ≥ 0`,
starting at `(x₀,0)` with `x₀ ≥ 0`, the ratio `X t / t` converges almost surely to
`-A'(0) / (2 A(0))`. Here `A(0) = 1/2`, `A` decreases strictly to zero on the nonnegative
half-line, and `D = A'`. Derivatives of the boundary value solution at zero are right derivatives.

For `δ > 0` there is a function `B` with `B(0) = 0` such that `A''(z) = -2δ B(z) + 2γ z A(z)`
and `B'(z) = -A'(z) - (γ/δ) B(z)`. For `δ = 0` only the Airy equation `A''(z) = 2γ z A(z)`
remains. With `b = (2γ)^(1/3)`, one has `A(z) = Ai(b z) / (2 Ai(0))` and speed
`-Ai'(0) b / (2 Ai(0))`, using the Airy function `airy` defined by the contour integral.
Its derivative at zero exists and its value there is nonzero.

Source: [A. Depperschmidt, N. Ketterer and P. Pfaffelhuber, *Realistic extensions of a Brownian
ratchet for protein translocation* (Theorem 2.2, (2.7), and Remark 2.6(3), (2.8),
pp. 8–9)][depperschmidt2011ratchet]. -/
public theorem_wanted modelII_speed {Ω : Type*} [_mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [_hP : IsProbabilityMeasure P] (γ δ x₀ : ℝ) (X R : ℝ≥0 → Ω → ℝ) :
    IsModelII γ δ x₀ X R P →
    ∃ A D : ℝ → ℝ, A 0 = 1 / 2 ∧ StrictAntiOn A (Ici 0) ∧ Tendsto A atTop (𝓝 0) ∧
      (∀ z ∈ Ici 0, HasDerivWithinAt A (D z) (Ici 0) z) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω / (t : ℝ)) atTop (𝓝 (-D 0 / (2 * A 0)))) ∧
      if δ = 0 then
        let b := (2 * γ) ^ (1 / 3 : ℝ)
        (∀ z ∈ Ici 0, HasDerivWithinAt D (2 * γ * z * A z) (Ici 0) z) ∧
          airy 0 ≠ 0 ∧ DifferentiableAt ℝ airy 0 ∧
          (∀ z ∈ Ici 0, A z = airy (b * z) / (2 * airy 0)) ∧
          -D 0 / (2 * A 0) = -deriv airy 0 / (2 * airy 0) * b
      else
        ∃ B : ℝ → ℝ, B 0 = 0 ∧ ∀ z ∈ Ici 0,
          HasDerivWithinAt D (-2 * δ * B z + 2 * γ * z * A z) (Ici 0) z ∧
          HasDerivWithinAt B (-D z - γ / δ * B z) (Ici 0) z

end Biology.BrokenBrownianRatchet
