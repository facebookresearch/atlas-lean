/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.StrideRemainder

open Polynomial StrideRemainder

-- Width zero forces both polynomials to vanish, including when the power is one.
example {K : Type*} [Field K] [Fintype K] (G F : K[X]) :
    (G.degree < 0 ∧ F.degree < 2 ∧ ∃ Q, G = (X ^ 2 - X) * Q + F) ↔ G = 0 ∧ F = 0 := by
  simpa [grid] using formula 0 1 2 0 (by decide) (pow_zero _).symm (by decide) G F

-- With s = d = 2 the entry (0, 1) moves from exponent 2 to exponent 1.
example : ∃ Q : (ZMod 2)[X], (X ^ 2) ^ 2 = (X ^ 4 - X) * Q + X := by
  have h := formula 2 2 2 1 le_rfl (by simp [ZMod.card]) le_rfl
    (X ^ 2 : (ZMod 2)[X]) X
  refine (h.mpr ?_).2.2
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_, ?_⟩ <;>
    simp [grid, Fin.sum_univ_two]
