/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.DiagonalizableProfiles
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Matrix.DiagonalizableProfileTests

open Module

private abbrev K := ZMod 3
private abbrev M := Matrix (Fin 2) (Fin 2) K
private noncomputable abbrev G (k : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin k) K)
private def orders (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 2 else 48

private lemma small_orders (k : ℕ) (hk : k ≤ 2) : G k = orders k := by
  rw [G, Matrix.card_GL_field, ZMod.card]; interval_cases k <;> decide

-- Eigenspaces of dimension one at 0 and 1, and dimension zero at 2, give 12 matrices.
private def m (a : K) : ℕ := if a = 2 then 0 else 1

example : Nat.card {A : M // (⨆ a : K, End.eigenspace A.toLin' a) = ⊤ ∧
    ∀ a, finrank K (End.eigenspace A.toLin' a) = m a} = 12 := by
  have h := natCard_diagonalizable_eigenspace_profile K (n := 2) m (by decide)
  change _ * (∏ a : K, G (m a)) = G 2 at h
  have hprod : (∏ a : K, G (m a)) = 4 := by
    calc
      _ = ∏ a : K, orders (m a) :=
        Finset.prod_congr rfl fun a _ => small_orders _ (by unfold m; split <;> decide)
      _ = 4 := by decide
  rw [hprod, small_orders 2 (by decide)] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h

-- The sum over the six labelled profiles gives Morrison's ternary dimension-two value.
example : Nat.card {A : M // (⨆ a : K, End.eigenspace A.toLin' a) = ⊤} = 39 := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCard_diagonalizable_eq_sum_profiles]
  have hG (k : Fin 3) : (Nat.card (Matrix.GeneralLinearGroup (Fin (k : ℕ)) K) : ℚ) =
      orders k := by rw [← small_orders _ (Nat.le_of_lt_succ k.isLt)]
  simp_rw [hG, show (Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) : ℚ) = 48 by
    exact_mod_cast small_orders 2 (by decide)]
  decide +kernel

-- Independently enumerate all 81 matrices: X³−X splits into distinct linear factors over 𝔽₃,
-- so precisely the diagonalizable matrices satisfy A³=A.
example : (Finset.univ.filter (fun A : M => A ^ 3 = A)).card = 39 := by decide +kernel

end Matrix.DiagonalizableProfileTests
