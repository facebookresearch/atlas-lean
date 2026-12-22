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
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Boundary traces in linear acoustics
-/

@[expose] public section

open Set

namespace WantedExt.Physics

/-- Let `v` and `r` be axial velocity and excess density for linear sound in a gas at rest
with density `ρ₀ > 0`. The pressure law `p` has positive derivative `cSq` at `ρ₀`, so the
linear excess pressure is `cSq * r`. On an open time interval `I`, both fields are C¹ up to
`x = 0` from the right and satisfy `ρ₀ vₜ + cSq rₓ = 0` and `rₜ + ρ₀ vₓ = 0` for `x > 0`.

At the fixed left end, prescribing zero velocity throughout `I` (closed end) gives zero
velocity and zero right spatial derivative of excess density there. Prescribing zero excess
pressure throughout `I` (open end) gives zero excess density and zero right spatial derivative
of velocity.

Source: [V. Ivrii, *Partial Differential Equations* (University of Toronto, 2021 snapshot,
Example 1.4.3, (1.4.3)–(1.4.7), pp. 16–17; §2.6.2, (A)–(D) and cases (a)–(b),
p. 77)][ivrii2021pde]. -/
theorem_wanted acousticPipeEnd_traces (I : Set ℝ) (hI : IsOpen I) (hInt : I.OrdConnected)
    (ρ₀ cSq : ℝ) (p : ℝ → ℝ) (hρ : 0 < ρ₀) (hp : HasDerivAt p cSq ρ₀) (hc : 0 < cSq)
    (v r : ℝ × ℝ → ℝ) (hv : ContDiffOn ℝ 1 v (Ici 0 ×ˢ I))
    (hr : ContDiffOn ℝ 1 r (Ici 0 ×ˢ I))
    (hmom : ∀ x > 0, ∀ t ∈ I,
      ρ₀ * deriv (fun s => v (x, s)) t + cSq * deriv (fun y => r (y, t)) x = 0)
    (hmass : ∀ x > 0, ∀ t ∈ I,
      deriv (fun s => r (x, s)) t + ρ₀ * deriv (fun y => v (y, t)) x = 0) :
    ((∀ t ∈ I, v (0, t) = 0) → ∀ t ∈ I,
      v (0, t) = 0 ∧ HasDerivWithinAt (fun x => r (x, t)) 0 (Ici 0) 0) ∧
    ((∀ t ∈ I, cSq * r (0, t) = 0) → ∀ t ∈ I,
      r (0, t) = 0 ∧ HasDerivWithinAt (fun x => v (x, t)) 0 (Ici 0) 0)

end WantedExt.Physics
