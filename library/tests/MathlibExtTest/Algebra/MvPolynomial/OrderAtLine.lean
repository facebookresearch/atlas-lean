/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.OrderAtLine

/-!
# Tests for multiplicity under restriction to an affine line

The criterion applies to `X₀ X₁` on the diagonal; `X₀ - X₁` restricts to `0` on the diagonal, the
case of a restriction that vanishes identically; with direction `b = 0` the restriction of
`X₀ + 1` is the constant `1`, so the criterion forces `X₀ + 1` to have order `0` at the origin.
-/

open MvPolynomial

namespace MathlibExtTest.Algebra.MvPolynomial.OrderAtLine

/-- The criterion for `X₀ X₁` over `ℚ` on the diagonal through the origin. -/
example (t : ℚ) :
    (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).orderAt (0 + t • fun _ => 1) ≤
      (aeval (fun i => C ((0 : Fin 2 → ℚ) i) + C ((fun _ => 1 : Fin 2 → ℚ) i) * X ())
        (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) : MvPolynomial Unit ℚ).orderAt fun _ => t :=
  orderAt_le_orderAt_aeval_line (by norm_num) _ _ _ _

/-- On the diagonal through the origin, `X₀ - X₁` restricts to `0`, whose order of vanishing is
`⊤`. -/
example (t : ℚ) :
    (aeval (fun i => C ((0 : Fin 2 → ℚ) i) + C ((fun _ => 1 : Fin 2 → ℚ) i) * X ())
      (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) : MvPolynomial Unit ℚ).orderAt (fun _ => t) = ⊤ := by
  have h : (aeval (fun i => C ((0 : Fin 2 → ℚ) i) + C ((fun _ => 1 : Fin 2 → ℚ) i) * X ())
      (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) : MvPolynomial Unit ℚ) = 0 := by
    simp
  rw [h, orderAt_zero]

/-- With direction `b = 0`, the restriction of `X₀ + 1` is the constant `1`, of order `0`, so
the criterion forces `X₀ + 1` to have order `0` at the origin. -/
example : (X 0 + 1 : MvPolynomial (Fin 1) ℚ).orderAt 0 = 0 := by
  have h := orderAt_le_orderAt_aeval_line le_rfl (X 0 + 1 : MvPolynomial (Fin 1) ℚ) 0 0 0
  have hQ : (aeval (fun i => C ((0 : Fin 1 → ℚ) i) + C ((0 : Fin 1 → ℚ) i) * X ())
      (X 0 + 1 : MvPolynomial (Fin 1) ℚ) : MvPolynomial Unit ℚ) = C 1 := by
    simp
  rw [hQ, orderAt_C_of_ne_zero one_ne_zero] at h
  simpa using h

end MathlibExtTest.Algebra.MvPolynomial.OrderAtLine
