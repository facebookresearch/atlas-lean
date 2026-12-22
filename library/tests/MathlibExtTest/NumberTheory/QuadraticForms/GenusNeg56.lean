/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.GenusNeg56
import Mathlib.Tactic.Linarith

open BinaryQuadraticForm BinaryQuadraticForm.FormClass

local instance : Fact (¬ IsSquare (-56 : ℤ)) :=
  ⟨by rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]⟩

local instance : Fact ((-56 : ℤ) % 4 = 0 ∨ (-56 : ℤ) % 4 = 1) := ⟨by decide⟩

example : ¬ SameGenus (mk (D := -56) 2 0 7 (by decide) (by decide))
    (mk (D := -56) 3 2 5 (by decide) (by decide)) := by
  let T := mk (D := -56) 2 0 7 (by decide) (by decide)
  let G := mk (D := -56) 3 2 5 (by decide) (by decide)
  have hT : T ∈ posDefSubgroup (-56) (by decide) := (mk_mem_posDefSubgroup _).mpr (by decide)
  have hG : G ∈ posDefSubgroup (-56) (by decide) := (mk_mem_posDefSubgroup _).mpr (by decide)
  intro he
  have h := (genera_neg56.1 T hT G hG).mp he
  rw [genera_neg56.2.2.1, genera_neg56.2.2.2.1] at h
  exact (by decide : (1 : ℤ) ≠ -1) h
