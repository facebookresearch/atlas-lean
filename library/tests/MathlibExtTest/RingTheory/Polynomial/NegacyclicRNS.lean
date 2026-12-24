/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Polynomial.NegacyclicRNS
import Mathlib.Tactic.FinCases

/-!
# Negacyclic RNS examples

The base `(3, 4)` includes a composite even modulus. Read both coefficients of `5 + 11X`
and reconstruct the scalar with residues `2` and `3`.
-/

open NegacyclicRing
open scoped Function

local notation "Q" => (![3, 4] : Fin 2 → ℕ)

private theorem coprime : Pairwise (Nat.Coprime on Q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

example :
    let a := (coeffEquiv (ZMod (∏ i, Q i)) 2).symm ![5, 11]
    let b := rnsRepresentation Q coprime 2 (by decide) a
    ∀ i j : Fin 2, coeffEquiv _ 2 (b i) j = ((![![2, 2], ![1, 3]] i j : ℕ) : ZMod (Q i)) := by
  intro a b i j
  unfold b a
  rw [rnsRepresentation_coeff, LinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_ofNat] <;> decide

example :
    let x : ∀ i, ZMod (Q i) := fun i => if i = 0 then 2 else 3
    (∑ i, let m := (∏ j, Q j) / Q i
          ((x i).val : ZMod (∏ j, Q j)) * ((m : ZMod (Q i))⁻¹).val * m) = 11 := by
  intro x
  rw [← rns_reconstruct Q coprime (by decide) x]
  apply (ZMod.prodEquivPi Q coprime).injective
  rw [RingEquiv.apply_symm_apply]
  funext i
  rw [ZMod.prodEquivPi_apply, map_ofNat]
  fin_cases i <;> decide

-- At the midpoint the centered representative is negative.
example : Int.bmod (6 : ZMod 12).val 12 = -6 := by decide

-- Neither single residue determines a new base-5 digit (extension to 60) or the result of
-- rounding 4x/12 modulo 4. Compare 0 with 3 or 4, all in the centered interval for 12.
example : ∀ i : Fin 2, ∃ x : ℕ, x < 6 ∧ (x : ZMod (Q i)) = 0 ∧ (x : ZMod 5) ≠ 0 ∧
    (((4 * x + 6) / 12 : ℕ) : ZMod 4) ≠ 0 := by
  intro i
  exact ⟨Q i, by fin_cases i <;> decide⟩
