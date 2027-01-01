/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace WantedExt.Biology.RollingCarpetWanted

open Filter Topology

/-- The bistable growth term of the killing-strategy problem (P₁) of Almeida, Leculier and
Vauchelet: `g` is `C¹` on `[0, 1]`, vanishes at `0`, `α` and `1`, is negative on `(0, α)` and
positive on `(α, 1)`, with `∂g(0) < 0`, `∂g(1) < 0`, `∂g(α) > 0` and `∫₀¹ g > 0`, so the natural
travelling wave invades the empty state. -/
structure IsBistableReaction (g : ℝ → ℝ) (α : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  smooth : ContDiffOn ℝ 1 g (Set.Icc 0 1)
  root_zero : g 0 = 0
  root_alpha : g α = 0
  root_one : g 1 = 0
  stable_zero : derivWithin g (Set.Icc 0 1) 0 < 0
  stable_one : derivWithin g (Set.Icc 0 1) 1 < 0
  unstable_alpha : 0 < derivWithin g (Set.Icc 0 1) α
  negative_below_alpha : ∀ u ∈ Set.Ioo 0 α, g u < 0
  positive_above_alpha : ∀ u ∈ Set.Ioo α 1, 0 < g u
  invasion : 0 < ∫ u in (0 : ℝ)..1, g u

/-- The balance point `β ∈ (α, 1)` of the page, where the integral of `g` from `0` vanishes. -/
def IsBalancePoint (g : ℝ → ℝ) (α β : ℝ) : Prop :=
  β ∈ Set.Ioo α 1 ∧ ∫ u in (0 : ℝ)..β, g u = 0

/-- A solution of the moving-frame problem (P₁) of Almeida, Leculier and Vauchelet with speed `c`,
killing interval `(0, L)` and killing rate `μ`: a profile `u` with derivative `u'`, twice
differentiable off `{0, L}`, with `0 ≤ u ≤ 1`, `-c u' - u'' = g(u)` outside `[0, L]`,
`-c u' - u'' = -μ u` inside it, `u(-∞) = 1` and `u(+∞) = 0`. -/
def IsKillingCarpetWave (g : ℝ → ℝ) (μ c L : ℝ) (u u' : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt u (u' x) x) ∧
    (∀ x ∉ ({0, L} : Set ℝ), ∃ v, HasDerivAt u' v x ∧
      -c * u' x - v = (if x < 0 ∨ L < x then g (u x) else -μ * u x)) ∧
    (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0)

/-- The minimal solution of (P₁), which is the one the source selects (its Definition 2): a
solution that no other solution lies below on `[0, ∞)`. The source's Theorem 1 is about this
solution, and notes that its statement could fail for another choice. -/
def IsMinimalKillingCarpetWave (g : ℝ → ℝ) (μ c L : ℝ) (u u' : ℝ → ℝ) : Prop :=
  IsKillingCarpetWave g μ c L u u' ∧
    ∀ v v', IsKillingCarpetWave g μ c L v v' → (∀ x, 0 ≤ x → v x ≤ u x) → v = u

/-- **The threshold length of the rolling carpet** (Almeida, Leculier and Vauchelet, Theorem 1).
For a bistable `g` and a killing rate `μ` with `-μ u ≤ g u` on `[0, 1]`, there are a positive `Λ₀`
and a strictly decreasing bijection `Λ` from the speeds `(-∞, 0]` onto the lengths `[Λ₀, ∞)` such
that, for every speed `c ≤ 0`: below the threshold there is no minimal solution of (P₁); above it
there is a strictly decreasing one, a wave pushing the population back at speed `|c|`; and minimal
solutions for larger lengths lie below those for smaller ones. The source's further claim, that
below the threshold the solution with `u(-∞) = 1` also has `u(+∞) = 1`, is not stated here.

Source: L. Almeida, A. Leculier and N. Vauchelet, "Analysis of the 'rolling carpet' strategy to
eradicate an invasive species", SIAM J. Math. Anal. 55(1) (2023), 275-309, Theorem 1 with
Definition 2 (Section 2 of arXiv:2106.11252). -/
public theorem_wanted exists_killingThreshold {g : ℝ → ℝ} {α μ : ℝ}
    (hg : IsBistableReaction g α) (hμ : 0 < μ)
    (hμg : ∀ u ∈ Set.Icc (0 : ℝ) 1, -μ * u ≤ g u) :
    ∃ Λ₀ > 0, ∃ Λ : ℝ → ℝ,
      (StrictAntiOn Λ (Set.Iic 0) ∧ Set.BijOn Λ (Set.Iic 0) (Set.Ici Λ₀)) ∧
      (∀ c ≤ (0 : ℝ), ∀ L < Λ c, ¬ ∃ u u', IsMinimalKillingCarpetWave g μ c L u u') ∧
      (∀ c ≤ (0 : ℝ), ∀ L > Λ c, ∃ u u', IsMinimalKillingCarpetWave g μ c L u u' ∧
        StrictAnti u) ∧
      ∀ c ≤ (0 : ℝ), ∀ L₁ L₂, Λ c < L₁ → L₁ < L₂ → ∀ u₁ u₁' u₂ u₂',
        IsMinimalKillingCarpetWave g μ c L₁ u₁ u₁' →
          IsMinimalKillingCarpetWave g μ c L₂ u₂ u₂' → ∀ x, u₂ x ≤ u₁ x

/-- **At the threshold** (Almeida, Leculier and Vauchelet, Theorem 1). When `g` is convex on
`(0, α)`, the threshold length itself carries a minimal solution exactly for the slow carpets: for
`-2 √(∂g(α)) < c ≤ 0` there is one, and it leaves the killing interval at a value above `α` and at
most the balance point `β`; for `c ≤ -2 √(∂g(α))` there is none, and the supremum of the exit values
`u(L)` of the minimal solutions over `L > Λ(c)` is `α`.

A flat exit, `u' (Λ c) = 0`, is not part of the statement. At speed `0` a flat exit has the value
`β`, and the length that a solution needs grows again as its exit value approaches `β`, so the
shortest interval doesn't give a flat exit. For `μ = 1` and `g t = t * (t - 1/4) * (1 - t)`, the
solution with the flat exit has another one below it for the same length, so it is not minimal.

Source: L. Almeida, A. Leculier and N. Vauchelet, "Analysis of the 'rolling carpet' strategy to
eradicate an invasive species", SIAM J. Math. Anal. 55(1) (2023), 275-309, Theorem 1 with
Definition 2 (Section 2 of arXiv:2106.11252). -/
public theorem_wanted killingThreshold_behaviour {g : ℝ → ℝ} {α β μ Λ₀ : ℝ} {Λ : ℝ → ℝ}
    (hg : IsBistableReaction g α) (hβ : IsBalancePoint g α β) (hμ : 0 < μ)
    (hμg : ∀ u ∈ Set.Icc (0 : ℝ) 1, -μ * u ≤ g u) (hconv : ConvexOn ℝ (Set.Ioo 0 α) g)
    (hΛ : (StrictAntiOn Λ (Set.Iic 0) ∧ Set.BijOn Λ (Set.Iic 0) (Set.Ici Λ₀)) ∧
      (∀ c ≤ (0 : ℝ), ∀ L < Λ c, ¬ ∃ u u', IsMinimalKillingCarpetWave g μ c L u u') ∧
      ∀ c ≤ (0 : ℝ), ∀ L > Λ c, ∃ u u', IsMinimalKillingCarpetWave g μ c L u u' ∧
        StrictAnti u) :
    (∀ c, -2 * Real.sqrt (derivWithin g (Set.Icc 0 1) α) < c → c ≤ 0 →
        ∃ u u', IsMinimalKillingCarpetWave g μ c (Λ c) u u' ∧
          α < u (Λ c) ∧ u (Λ c) ≤ β) ∧
      ∀ c ≤ -2 * Real.sqrt (derivWithin g (Set.Icc 0 1) α),
        (¬ ∃ u u', IsMinimalKillingCarpetWave g μ c (Λ c) u u') ∧
          IsLUB {y | ∃ L > Λ c, ∃ u u', IsMinimalKillingCarpetWave g μ c L u u' ∧ y = u L} α

end WantedExt.Biology.RollingCarpetWanted
