/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RealQuadraticFourteenClassNumberOne

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.Rat

open MetaMathlibExt NumberField QuadraticAlgebra

example : letI : Fact (¬ IsSquare (14 : ℚ)) :=
      ⟨fun h ↦ (by decide +kernel : ¬ IsSquare (14 : ℕ)) (Rat.isSquare_natCast_iff.mp h)⟩
    letI : NumberField (QuadraticAlgebra ℚ 14 0) := ⟨⟩
    classNumber (QuadraticAlgebra ℚ 14 0) = 1 := by
  let : Fact (¬ IsSquare (14 : ℚ)) :=
    ⟨fun h ↦ (by decide +kernel : ¬ IsSquare (14 : ℕ)) (Rat.isSquare_natCast_iff.mp h)⟩
  let : NumberField (QuadraticAlgebra ℚ 14 0) := ⟨⟩
  apply real_quadratic_fourteen_class_number_one _ (finrank_eq_two 14 0) omega
  rw [sq, omega_mul_omega_eq_mk]; rfl
