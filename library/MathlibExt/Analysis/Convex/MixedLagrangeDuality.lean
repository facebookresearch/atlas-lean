/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.LagrangeDuality
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lagrange duality with equality multipliers

The equality residual is zero at feasible points, so its multiplier may have either sign.
Moving its pairing into the objective lets the mixed problem reuse the inequality Lagrangian.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.LagrangeDuality

variable {E ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Infimum of the Lagrangian over the common effective domain. The equality residual `a` is
paired with a free multiplier `ν`; the inequalities `f` have multipliers `μ`. -/
noncomputable def mixedDualFunction (D : Set E) (f₀ : E → ℝ) (f : ι → E → ℝ)
    (a : E → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : EReal :=
  dualFunction D (fun x ↦ f₀ x + ∑ j, ν j * a x j) f μ

/-- The supremum of the mixed dual function over nonnegative inequality multipliers and all
real equality multipliers, even when the equality equations are redundant. -/
noncomputable def mixedDualValue (D : Set E) (f₀ : E → ℝ) (f : ι → E → ℝ)
    (a : E → κ → ℝ) : EReal :=
  ⨆ (μ : ι → ℝ) (_ : 0 ≤ μ) (ν : κ → ℝ), mixedDualFunction D f₀ f a μ ν

/-- Weak duality for a mixed problem, with no regularity, independence, or convexity assumption:
no choice of a free equality multiplier improves on the primal value. -/
theorem mixedDualValue_le_primalValue (D : Set E) (f₀ : E → ℝ) (f : ι → E → ℝ)
    (a : E → κ → ℝ) :
    mixedDualValue D f₀ f a ≤ primalValue {x ∈ D | a x = 0} f₀ f := by
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun ν ↦ le_iInf₂ fun x hx ↦ ?_
  have h := dualFunction_le_of_feasible (f₀ := fun y ↦ f₀ y + ∑ j, ν j * a y j)
    hμ hx.1.1 hx.2
  simpa [mixedDualFunction, hx.1.2] using h

end MathlibExt.Analysis.Convex.LagrangeDuality
