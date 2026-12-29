/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import MathlibExt.Dynamics.IntegerMatrixOrbit

/-! # Tests for the orbits of integer matrices -/

open Function Matrix

private theorem shear_pow_mulVec (k : ℕ) :
    (!![1, 1; 0, 1] ^ k *ᵥ ![0, 1] : Fin 2 → ℤ) = ![(k : ℤ), 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private theorem not_isPreperiodicPt_shear :
    ¬ IsPreperiodicPt (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![0, 1] := by
  rw [isPreperiodicPt_mulVec_iff _ _ (Fintype.card_fin 2).le, shear_pow_mulVec, shear_pow_mulVec]
  decide

-- A quarter turn: every orbit is finite.
example (v : Fin 2 → ℤ) :
    IsPreperiodicPt (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).mulVec v := by
  have h1 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1 := by decide
  have h2 : 2 + (2 * 2).factorial = 2 + 4 * 6 := rfl
  rw [isPreperiodicPt_mulVec_iff _ _ (Fintype.card_fin 2).le, h2, pow_add, pow_mul, h1, one_pow,
    mul_one]

-- A shear: the orbit of `![0, 1]` is infinite, and it leaves the ball of radius 47 for good.
example {k : ℕ} (hk : ∀ i, |((!![1, 1; 0, 1] ^ k : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1]) i| ≤ 47) :
    k ≤ 9074 := by
  refine le_of_abs_pow_mulVec_le (N := 2) (B := 47) (Fintype.card_fin 2).le
    not_isPreperiodicPt_shear (fun j hj i => ?_) hk
  have h : j ≤ 47 := Nat.le_of_lt_succ hj
  rw [shear_pow_mulVec]
  fin_cases i
  · exact abs_le.mpr ⟨by change (-47 : ℤ) ≤ j; omega, by change (j : ℤ) ≤ 47; omega⟩
  · change |(1 : ℤ)| ≤ 47
    decide

-- The orbit problem for integer matrices is decidable.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) :
    Decidable (w ∈ forwardOrbit A.mulVec v) :=
  decidable_of_iff' _ <| mem_forwardOrbit_mulVec_iff_exists_le A v w (N := n)
    (a := ∑ i, ∑ j, (A i j).natAbs) (b := ∑ i, ((v i).natAbs + (w i).natAbs))
    (Fintype.card_fin n).le
    (fun i j => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.single_le_sum (f := fun j => (A i j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (A i j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)))
    (fun i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Nat.le_add_right _ (w i).natAbs).trans
        (Finset.single_le_sum (f := fun i => (v i).natAbs + (w i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    (fun i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Nat.le_add_left _ (v i).natAbs).trans
        (Finset.single_le_sum (f := fun i => (v i).natAbs + (w i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
