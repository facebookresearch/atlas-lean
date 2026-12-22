/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility

/-! # Tests for the parity condition on Lucas companion divisibility -/

open MetaMathlibExt

example : lucasV fibonacciLucasParams 2 ∣ lucasV fibonacciLucasParams 6 :=
  (lucasU_dvd_and_lucasV_dvd_of_dvd fibonacciLucasParams 2 6 (by decide)).2 ⟨1, rfl⟩

-- The same divisibility need not hold when the index quotient is even: 3 does not divide 7.
example : ¬ lucasV fibonacciLucasParams 2 ∣ lucasV fibonacciLucasParams 4 := by decide

example : lucasU fibonacciLucasParams 0 ∣ lucasU fibonacciLucasParams 0 :=
  (lucasU_dvd_and_lucasV_dvd_of_dvd fibonacciLucasParams 0 0 (dvd_refl _)).1
