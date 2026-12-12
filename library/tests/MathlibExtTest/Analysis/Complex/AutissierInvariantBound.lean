/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.AutissierInvariantBound
import MathlibExt.Analysis.Complex.SiegelInjectivityDiameter
import MathlibExt.Analysis.Complex.SiegelInjectivityDiameterDef

open Complex Matrix
open scoped Real

variable {g : ℕ}

-- The bound, with the positive definiteness of `Y⁻¹` obtained from that of `Y`.
example [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    ((π / (6 * (min √(hτ.2.inv.succMin 0) √(π / (3 * g))) ^ 2) +
        g * Real.log (min √(hτ.2.inv.succMin 0) √(π / (3 * g))) +
        g / 2 * Real.log (3 * g / (π * Real.exp 1)) : ℝ) : EReal) ≤
      2 * Siegel.autissierInvariant τ :=
  Siegel.le_two_mul_autissierInvariant hτ hτ.2.inv

-- On Siegel's fundamental domain, the same bound with the injectivity diameter `ρ(τ)` in place
-- of `λ₁(Y⁻¹)`, by Autissier's Lemme 3.2: `min(ρ(τ), √(π/(3g))) = min(λ₁(Y⁻¹), √(π/(3g)))`.
example [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.fundamentalDomain g) :
    ((π / (6 * (min (Siegel.injectivityDiameter τ) √(π / (3 * g))) ^ 2) +
        g * Real.log (min (Siegel.injectivityDiameter τ) √(π / (3 * g))) +
        g / 2 * Real.log (3 * g / (π * Real.exp 1)) : ℝ) : EReal) ≤
      2 * Siegel.autissierInvariant τ := by
  rw [Siegel.injectivityDiameter_eq_iInf_sqrt_quadForm hτ.1,
    Siegel.min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv hτ hτ.1.2.inv]
  exact Siegel.le_two_mul_autissierInvariant hτ.1 _

#print axioms Siegel.le_two_mul_autissierInvariant
