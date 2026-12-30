/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ResidueClassProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Examples for the cyclic product criterion -/

open MathlibExt.GroupTheory.ResidueClassProduct

namespace MathlibExtTest.GroupTheory.ResidueClassProduct

example (n : Fin 0 → ℕ) : Nonempty ((∀ i, C (n i)) ≃* C 1) := by
  have h := criterion n (fun i => Fin.elim0 i)
  rw [Fin.prod_univ_zero] at h
  exact h.mpr (fun {i} => Fin.elim0 i)

-- Repeated moduli are allowed when they are one.
example (k : ℕ) : Nonempty ((Fin k → C 1) ≃* C 1) := by
  have h := criterion (fun _ : Fin k => 1) (fun _ => Nat.zero_lt_one)
  rw [Finset.prod_const_one] at h
  exact h.mpr (fun {_ _} _ => Nat.coprime_one_left _)

example : Nonempty ((∀ i : Fin 2, C (![2, 3] i)) ≃* C 6) := by
  have h := criterion ![2, 3] (by decide)
  rw [Fin.prod_univ_two] at h
  apply h.mpr
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

example : ¬Nonempty ((∀ i : Fin 2, C (![2, 4] i)) ≃* C 8) := by
  have h := criterion ![2, 4] (by decide)
  rw [Fin.prod_univ_two] at h
  intro e
  exact (by decide : ¬Nat.Coprime 2 4) (h.mp e (show (0 : Fin 2) ≠ 1 by decide))

end MathlibExtTest.GroupTheory.ResidueClassProduct
