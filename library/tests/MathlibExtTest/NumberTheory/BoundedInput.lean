/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.NumberTheory.BoundedInput

open BoundedInput

-- A wholly negative interval contains no natural number, not even zero.
example (f : List (ℤ × (Fin 4 → ℕ))) : accepts [(-2, 0)] [(-1, 0)] f := by
  apply accepts_of_empty _ _ _ 0
  simp [bound_eval]

-- Both endpoints are included: the constant equation 1 = 0 fails at the singleton {0}.
example : ¬ accepts [] [] [(1, ![0, 0, 0, 0])] := by
  intro h
  obtain ⟨u, hu⟩ := (rules _ _ _).mp h
  obtain ⟨y, z, he⟩ := hu 0 (by simp [bound_eval])
  simp [equation_eval, Fin.prod_univ_four] at he

-- The two x terms contribute 2x - x, and the witness y = x varies with x.
example (L U : List (ℤ × ℕ)) :
    accepts L U [(2, ![0, 1, 0, 0]), (-1, ![0, 1, 0, 0]), (-1, ![0, 0, 1, 0])] := by
  refine ⟨0, fun x _ _ => ⟨x, 0, ?_⟩⟩
  simp [equation_eval, Fin.prod_univ_four]
  omega
