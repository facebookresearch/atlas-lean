/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Ovarian follicle activation and growth

Compartment zero is the reserve. For `j : Fin d`, the transition from `j.castSucc` to
`j.succ` moves a follicle one stage forward. The two discrete-stage models use the same
linear limit profile, but in the jump model the fast coordinates remain counts.

## References

* [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
  perturbation reduction in deterministic and stochastic models*
  (§§1, 3)][bonnet2019multiscale] (not read; unverified).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace OvarianFollicle

variable {d : ℕ}

/-- **Rescaled follicle compartments and their algebraic limit.** There are `d > 0` stages
beyond the reserve and the terminal maturation rate `f d` is zero. The baseline rates `f, g`,
feedback strengths `K₁, K₂`, scale `ε` and populations `x` are nonnegative. At time `t ≥ 0`,
write `Sᵣ = ∑ⱼ ωᵣⱼ xⱼ(t)` over stages `1,…,d`, with weights in `[0,1]`. The maturation and
death rates are `λᵢ = fᵢ / (1 + K₁ᵢ S₁)` and `μᵢ = gᵢ (1 + K₂ᵢ S₂)`. This is the common-weight
case of (4) and (9): set the source's reserve weights `a, b` to `ω₁, ω₂`, respectively.

For all such times `x₀' = -(λ₀ + μ₀)x₀`. For `1 ≤ i ≤ d` the net flux is
`λᵢ₋₁ xᵢ₋₁ - (λᵢ + μᵢ)xᵢ`. When `ε > 0`, `xᵢ'` is this flux divided by `ε`; when `ε = 0`
the flux itself must vanish, including at zero. Derivatives at zero are from the right.
This predicate does not prescribe initial values.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§§1.1–1.3, (4), (8), (9),
(11))][bonnet2019multiscale] (not read; unverified). -/
def IsCompartmentSolution (f g K₁ K₂ : Fin (d + 1) → ℝ≥0) (ω₁ ω₂ : Fin d → unitInterval)
    (ε : ℝ≥0) (x : ℝ → Fin (d + 1) → ℝ≥0) : Prop :=
  0 < d ∧ f (Fin.last d) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
    let load (w : Fin d → unitInterval) := ∑ j, (w j : ℝ) * (x t j.succ : ℝ)
    let mature (i) := (f i : ℝ) / (1 + (K₁ i : ℝ) * load ω₁)
    let death (i) := (g i : ℝ) * (1 + (K₂ i : ℝ) * load ω₂)
    let loss (i) := (mature i + death i) * (x t i : ℝ)
    HasDerivWithinAt (fun s => (x s 0 : ℝ)) (-(loss 0)) (Ici 0) t ∧
      ∀ j : Fin d,
        let net := mature j.castSucc * (x t j.castSucc : ℝ) - loss j.succ
        if ε = 0 then net = 0
        else HasDerivWithinAt (fun s => (x s j.succ : ℝ)) (net / ε) (Ici 0) t

/-- **Linear follicle profile.** For nonnegative rates `f, g` on stages `0,…,d` and initial
reserve `a₀ ≥ 0`, the value at real time `t` and stage `i` is `a₀ exp(-(f₀ + g₀)t)` times
`∏_{0 ≤ j < i} fⱼ / (fⱼ₊₁ + gⱼ₊₁)`. The product is one at stage zero. Division by zero gives
zero outside the model's positive-exit regime.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§1.3, (12); §3.2,
(41)–(42))][bonnet2019multiscale] (not read; unverified). -/
noncomputable def linearProfile (f g : Fin (d + 1) → ℝ≥0) (a₀ : ℝ≥0) (t : ℝ)
    (i : Fin (d + 1)) : ℝ≥0 :=
  (∏ j : Fin d with j.val < i.val, f j.castSucc / (f j.succ + g j.succ)) *
    (a₀ * (Real.exp (-((f 0 : ℝ) + g 0) * t)).toNNReal)

/-- **Path equation for linear follicle counts.** For `d > 0`, `f d = 0`, nonnegative rates
`f, g` and `ε > 0`, `N` records nonnegative integer counts at stages `0,…,d`. The rescaled
reserve is `ε N₀`. Each count must be integrable on every `[0,t]`, `t ≥ 0`. Set `uᵢ` to that
integral divided by `ε` only for `i > 0`, and to the integral itself for `i = 0`.
Given natural-valued clocks `Y`, the cumulative transfers and deaths by time `t` are
`Mᵢ = Y(i,true)(fᵢ uᵢ)` and `Dᵢ = Y(i,false)(gᵢ uᵢ)`.
At each such time `Nᵢ(t) + Mᵢ + Dᵢ` equals `Nᵢ(0)` plus `Mᵢ₋₁` for positive stages and
just `N₀(0)` for the reserve. This is a path condition, not a law on the clocks.

Source: [C. Bonnet et al., *Multiscale population dynamics in reproductive biology: singular
perturbation reduction in deterministic and stochastic models* (§3.1, (36); §3.3,
(45)–(46))][bonnet2019multiscale] (not read; unverified). -/
def IsCountPath (f g : Fin (d + 1) → ℝ≥0) (ε : Ioi (0 : ℝ≥0))
    (Y : Fin (d + 1) × Bool → ℝ≥0 → ℕ) (N : ℝ → Fin (d + 1) → ℕ) : Prop :=
  0 < d ∧ f (Fin.last d) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
    (∀ i, IntervalIntegrable (fun s => (N s i : ℝ)) volume 0 t) ∧
    let u (i : Fin (d + 1)) :=
      (∫ s in (0 : ℝ)..t, (N s i : ℝ)).toNNReal / (if i = 0 then 1 else ε.val)
    let transfer (i) := Y (i, true) (f i * u i)
    let death (i) := Y (i, false) (g i * u i)
    N t 0 + transfer 0 + death 0 = N 0 0 ∧
      ∀ j : Fin d, N t j.succ + transfer j.succ + death j.succ = N 0 j.succ + transfer j.castSucc

end OvarianFollicle
