/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Rat.Meyer

-- The threshold case with a single negative coefficient.
example : ∃ x : Fin 5 → ℚ, x ≠ 0 ∧ ∑ i, (![1, 1, 1, 1, -7] : Fin 5 → ℚ) i * x i ^ 2 = 0 :=
  Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le le_rfl _ ⟨0, by decide⟩ ⟨4, by decide⟩

#print axioms Padic.exists_diagonal_eq_zero_of_five_le
#print axioms Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le
