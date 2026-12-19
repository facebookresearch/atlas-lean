/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.TwistedEdwards
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

#check @TwistedEdwardsCurve
#check @TwistedEdwardsCurve.Equation
#check @TwistedEdwardsCurve.add
#check @TwistedEdwardsCurve.add_zero_one
#check @TwistedEdwardsCurve.zero_one_add
#check @TwistedEdwardsCurve.equation_zero_one
#check @TwistedEdwardsCurve.equation_add
#check @TwistedEdwardsCurve.ne_one_and_ne_neg_one_of_isSquare_of_not_isSquare

/-- The Edwards curve `x² + y² = 1 - x² y²` over `ℚ` (`a = 1`, `d = -1`). -/
def E₁ : TwistedEdwardsCurve ℚ := ⟨1, -1, one_ne_zero, by norm_num, by norm_num⟩

/-- `(1, 0)` lies on `E₁`. -/
example : E₁.Equation 1 0 := by simp [TwistedEdwardsCurve.Equation, E₁]

/-- Adding `(1, 0)` to itself on `E₁` gives `(0, -1)`, the point of order `2`. -/
example : E₁.add (1, 0) (1, 0) = (0, -1) := by norm_num [TwistedEdwardsCurve.add, E₁]

/-- On `E₁`, `d = -1` is not a square in `ℚ` and `a = 1` is, so the addition law is complete:
the denominators never vanish at rational points. -/
example {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E₁.Equation x₁ y₁) (h₂ : E₁.Equation x₂ y₂) :
    E₁.Equation (E₁.add (x₁, y₁) (x₂, y₂)).1 (E₁.add (x₁, y₁) (x₂, y₂)).2 := by
  have hsq : ¬ IsSquare E₁.d := by
    rintro ⟨r, hr⟩
    have : r * r = -1 := hr.symm
    nlinarith [mul_self_nonneg r]
  obtain ⟨hp, hm⟩ := E₁.ne_one_and_ne_neg_one_of_isSquare_of_not_isSquare
    ⟨1, by simp [E₁]⟩ hsq h₁ h₂
  exact E₁.equation_add h₁ h₂ hp hm
