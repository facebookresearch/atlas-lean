/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaloisResidueOrder
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

open Polynomial

-- Dropping the ideal and the Frobenius condition: one element of the Galois group whose order
-- every factor degree modulo `p` divides.
example {F : ℤ[X]} (hm : F.Monic) (sep : (F.map (Int.castRingHom ℚ)).Separable) (p : ℕ)
    [Fact p.Prime] :
    ∃ σ : (F.map (Int.castRingHom ℚ)).Gal, ∀ g : (ZMod p)[X], Irreducible g →
      g ∣ F.map (Int.castRingHom (ZMod p)) → g.natDegree ∣ orderOf σ := by
  obtain ⟨-, σ, -, -, -, h⟩ := exists_isArithFrobAt_natDegree_dvd_orderOf hm sep p
  exact ⟨σ, h⟩

-- `X ^ 2 + 1` stays irreducible modulo 3, so its Galois group over `ℚ` has an element of even
-- order.
example : ∃ σ : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ)).Gal, 2 ∣ orderOf σ := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
  have sep : ((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [show (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 - C (-1) by simp]
    exact separable_X_pow_sub_C _ (by norm_num) (by norm_num)
  have irr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]; decide
    · intro x; simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]; revert x; decide
  obtain ⟨-, σ, -, -, -, h⟩ := exists_isArithFrobAt_natDegree_dvd_orderOf hm sep 3
  have d := h (X ^ 2 + 1) irr (by simp)
  rw [show (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 by compute_degree!] at d
  exact ⟨σ, d⟩
