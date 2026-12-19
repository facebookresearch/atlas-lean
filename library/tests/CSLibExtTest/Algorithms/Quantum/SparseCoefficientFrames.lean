/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Quantum.SparseCoefficientFrames
import Mathlib.Algebra.Field.Rat
meta import CSLibExt.Algorithms.Quantum.SparseCoefficientFrames
meta import Mathlib.Algebra.Field.Rat

/-! # Peak depth and destructive interference with an untouched wire -/

namespace CSLibExtTest.SparseCoefficientFrames

open LocalCoefficient

private def bitIndex : (Fin 1 → Bool) ≃ Fin 2 where
  toFun x := if x 0 then 1 else 0
  invFun i _ := decide (i = 1)
  left_inv x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases h : x 0 <;> simp [h]
  right_inv i := by revert i; decide

-- A rational orthogonal gate on the first wire, with the second wire left untouched.
private def wireIndex : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun i := if i = 0 then .inl 0 else .inr 0
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv := by decide
  right_inv := by decide

private def reflect : Gate 2 ℚ where
  width := 1
  small := by decide
  rest := 1
  wires := wireIndex
  index := bitIndex
  table i j := if i = j then (if i = 0 then 3/5 else -3/5) else 4/5

private def basis (x : Fin 2 → Bool) : ℚ := if x 0 = false ∧ x 1 = true then 1 else 0

-- The first reflection sends amplitude 4/5 into 11; the second cancels both paths back to 11.
#guard evaluate basis [reflect] (fun _ => true) == (4/5,1)
#guard evaluate basis [reflect,reflect] (fun _ => true) == (0,2)
#guard evaluate basis [reflect,reflect] (fun i => decide (i = 1)) == (1,2)

-- Even the intermediate reflection cannot introduce support at an address with the wrong
-- untouched wire. No gates means no suspended frame.
#guard evaluate basis [reflect] (fun _ => false) == (0,1)
example : evaluate basis [] (fun i => decide (i = 1)) = (1,0) := by decide

end CSLibExtTest.SparseCoefficientFrames
