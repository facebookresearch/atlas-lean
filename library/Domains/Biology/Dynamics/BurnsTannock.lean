/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.ODE.DiscreteDelay
import Mathlib.Tactic.Ring

/-!
# The Burns–Tannock stem cell equation

The equation tracks the resting population. We take the amplification `A` as an argument so
that the same solution relation also describes the equation in units of one cell cycle and
one half-effect concentration.

## References

* [D. C. De Souza and A. R. Humphries, *Dynamics of a mathematical hematopoietic stem-cell
  population model* (§2, before §2.1) (not read; unverified)][desouza2017hematopoietic].
-/

@[expose] public section

open Set MathlibExt.Analysis.ODE.DiscreteDelay

namespace Domains.Biology.Dynamics.BurnsTannock

/-- The Hill rate `f θ^s / (θ^s + q^s)` of cycle entry at resting concentration `q`. In the
model `q ≥ 0` and the maximum `f`, half-effect level `θ` and real exponent `s` are positive. -/
noncomputable def entryRate (f θ s q : ℝ) : ℝ := f * θ ^ s / (θ ^ s + q ^ s)

/-- Amplification `2 exp(-γ τ)` after a cell cycle of length `τ`: two daughters per surviving
cell, with apoptosis rate `γ`. -/
noncomputable def amplification (γ τ : ℝ) : ℝ := 2 * Real.exp (-(γ * τ))

/-- A solution `Q` with history `φ` agrees with `φ` on `[-τ, 0]`, is continuous on `[-τ, ∞)`
and has right derivative `-(κ + β(Q(t))) Q(t) + A β(Q(t - τ)) Q(t - τ)` at every `t ≥ 0`,
where `β = entryRate f θ s`. When `τ ≥ 0`, values before `-τ` are irrelevant. The relation
imposes no sign or boundedness condition on the solution. -/
def IsSolution (f θ s κ A τ : ℝ) (φ Q : ℝ → ℝ) : Prop :=
  IsDelaySolution (fun _ q (y : Unit → ℝ) =>
    -(κ + entryRate f θ s q) * q + A * entryRate f θ s (y ()) * y ())
    (fun _ => τ) τ φ Q

/-- The candidate positive steady concentration `θ (f (A - 1) / κ - 1)^(1/s)` for
`A = 2 exp(-γ τ)`. It is intended for positive parameters with `κ < f (A - 1)`. -/
noncomputable def steadyLevel (f θ s κ γ τ : ℝ) : ℝ :=
  θ * (f * (amplification γ τ - 1) / κ - 1) ^ (1 / s)

/-- For the constant history `q`, the constant path `q` solves the equation exactly when
`((A - 1) β(q) - κ) q = 0`. This algebraic criterion needs no sign assumptions. -/
theorem isSolution_const_iff (f θ s κ A τ q : ℝ) :
    IsSolution f θ s κ A τ (fun _ => q) (fun _ => q) ↔
      ((A - 1) * entryRate f θ s q - κ) * q = 0 := by
  have h : -(κ + entryRate f θ s q) * q + A * entryRate f θ s q * q =
      ((A - 1) * entryRate f θ s q - κ) * q := by ring
  rw [← h]
  constructor
  · intro hQ
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hQ.hasDerivWithinAt 0 le_rfl)
      (hasDerivWithinAt_const 0 (Ici 0) q)
  · intro he
    refine ⟨fun _ _ => rfl, continuousOn_const, fun t _ => ?_⟩
    rw [he]
    exact hasDerivWithinAt_const _ _ _

/-- The zero history has the identically zero solution for every parameter choice. -/
theorem isSolution_zero (f θ s κ A τ : ℝ) : IsSolution f θ s κ A τ 0 0 :=
  (isSolution_const_iff f θ s κ A τ 0).2 (mul_zero _)

end Domains.Biology.Dynamics.BurnsTannock
