/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import MathlibExt.LinearAlgebra.Eigenspace.UnipotentContraction

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Eigenspace.UnipotentContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (T : End ℂ V)

-- A nonidentity contraction must have an eigenvalue different from one.
example (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (h : T ≠ 1) : ∃ z : ℂ, T.HasEigenvalue z ∧ z ≠ 1 := by
  by_contra! he
  exact h (T.eq_one_of_forall_eigenvalue_eq_one_of_norm_le he hc)

-- A characteristic polynomial that is a power of X - 1 suffices, without diagonalizability.
example (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (n : ℕ) (hp : T.charpoly = (X - 1) ^ n) : T = 1 := by
  refine T.eq_one_of_forall_eigenvalue_eq_one_of_norm_le (fun z hz ↦ ?_) hc
  have hroot := (T.hasEigenvalue_iff_isRoot_charpoly z).mp hz
  rw [hp, IsRoot.def, eval_pow, eval_sub, eval_X, eval_one] at hroot
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hroot)

end MathlibExtTest.LinearAlgebra.Eigenspace.UnipotentContraction
