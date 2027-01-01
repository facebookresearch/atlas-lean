/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.NumberTheory.StrideCodes

open Polynomial StrideCodes

variable {K : Type*} [Field K] [Finite K]

-- The polynomial 1 encodes width zero. The stride 1 is the zeroth power of the field size.
example (F : K[X]) : (F, 1, X) ∈ code K ↔ F = 0 := by
  simpa [member_zero_width_iff, show ∃ l : ℕ, 1 = Nat.card K ^ l from ⟨0, (pow_zero _).symm⟩]
    using rules F 0 1

-- An empty outer sum is allowed even at positive width.
example : ((0 : K[X]), X, X) ∈ code K := by
  simpa using (rules (0 : K[X]) 1 (Nat.card K ^ 0)).mpr (zero_member 1 0 (by simp))

example : ((X : K[X]), X, X) ∈ code K := by
  have h : member (X : K[X]) 1 1 := by
    refine ⟨le_rfl, ⟨0, (pow_zero _).symm⟩, 2, fun i _ => if i = 0 then 0 else 1, ?_⟩
    simp [Fin.sum_univ_two]
  simpa using (rules X 1 1).mpr h
