/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
import CSLibExt.Algorithms.Lean.DataStructures.StaticPolynomialEvaluation
import Mathlib.Algebra.Field.ZMod

/-!
# Static polynomial evaluation tests
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

open Polynomial

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem one_le_two : 1 ≤ 2 := by norm_num

private noncomputable def squarePlusOne : degreeLE (ZMod 5) ((2 : ℕ) : WithBot ℕ) :=
  ⟨X ^ 2 + 1, mem_degreeLE.2 <| by
    have h : (X ^ 2 + 1 : (ZMod 5)[X]).degree = 2 := by
      rw [degree_add_eq_left_of_degree_lt] <;> simp
    rw [h]
    rfl⟩

-- The answer to a query is the value of the input polynomial there: `2 ^ 2 + 1 = 0` in `ZMod 5`.
example : staticPolynomialEvaluation (ZMod 5) 2 one_le_two (squarePlusOne, 2) = 0 := by
  simp only [staticPolynomialEvaluation, squarePlusOne, eval_add, eval_pow, eval_X, eval_one]
  decide

-- The zero polynomial is an input, and every query answers zero on it.
example (x : ZMod 5) :
    staticPolynomialEvaluation (ZMod 5) 2 one_le_two (0, x) = 0 := by
  simp [staticPolynomialEvaluation]

-- The problem has the form that a static cell-probe structure takes.
example (S w t : ℕ) : Type :=
  staticCellProbeStructure (degreeLE (ZMod 5) ((2 : ℕ) : WithBot ℕ)) (ZMod 5) (ZMod 5)
    (staticPolynomialEvaluation (ZMod 5) 2 one_le_two) S w t

-- An input of degree at most two that vanishes at three distinct points is the zero polynomial.
example (P : degreeLE (ZMod 5) ((2 : ℕ) : WithBot ℕ))
    (h : ∀ x ∈ ({0, 1, 2} : Finset (ZMod 5)),
      staticPolynomialEvaluation (ZMod 5) 2 one_le_two (P, x) = 0) :
    P = 0 :=
  eq_of_staticPolynomialEvaluation_eq_on (ZMod 5) 2 one_le_two {0, 1, 2} (by decide)
    fun x hx => by simpa [staticPolynomialEvaluation] using h x hx

end Cslib.Algorithms.Lean.CellProbe
