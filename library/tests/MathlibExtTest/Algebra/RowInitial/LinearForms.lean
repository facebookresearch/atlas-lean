/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.RowInitial.LinearForms

open RowInitial MvPolynomial

-- Even when a monomial involves every row, a zero matrix has no pivots.
example {m n : ℕ} (o : MonomialOrder (Fin m × Fin n)) (M : Fin m × Fin n →₀ ℕ) :
    active (0 : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) ℚ)) o M = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨b, hb⟩ := mem_active.mp hi
  exact hb.ne_zero (by simp [form])
