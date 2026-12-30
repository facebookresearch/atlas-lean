/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.QuadraticForm
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the quadratic forms of Maynard's sieve
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.QuadraticForm

open MathlibExt.NumberTheory.MaynardSieve

-- For `c(p) = p` the weight at `15 = 3 · 5` is `1/((3 - 1)(5 - 1))`.
example : dualWeight 2 (fun p => (p : ℝ)) 15 = 1 / 8 := by
  have h : Squarefree 15 ∧ Nat.Coprime 15 2 := by decide +kernel
  have hφ : Nat.totient 15 = 8 := by decide +kernel
  rw [dualWeight, ite_eq_left h, prodPrimeFactors_sub_one h.1, hφ]
  norm_num

-- The weight vanishes at `9`, which is not squarefree.
example : dualWeight 2 (fun p => (p : ℝ)) 9 = 0 := by
  have h : ¬ Squarefree 9 := by decide +kernel
  simp [dualWeight, h]

/-- For `R = 1` the main term is `F(0)²`. -/
example (F : (Fin 2 → ℝ) → ℝ) : mainTermOne 1 F 1 = F 0 ^ 2 := by
  have h : CrossCoprime (1 : Fin 2 → ℕ) 1 := by decide
  have hbox : tupleBox 2 1 = {1} := by decide
  simp [mainTermOne, lamCoeff, yCoeff, IsSieveTuple, hbox, h, Pi.zero_def, sq]

end MathlibExtTest.NumberTheory.MaynardSieve.QuadraticForm
