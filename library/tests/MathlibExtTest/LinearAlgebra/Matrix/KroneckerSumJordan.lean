/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KroneckerSumJordan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! # Numerical profiles and a small-characteristic obstruction -/

open Matrix LinearMap Module
open scoped Kronecker
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

-- Sizes 3 and 4, with shifted eigenvalues 2 and −5, produce block sizes 6, 4, 2 at −3.
example :
    let M := (jordanBlock 3 (2 : ℚ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) +
      ((1 : Matrix (Fin 3) (Fin 3) ℚ) ⊗ₖ jordanBlock 4 (-5 : ℚ))
    let D := M.mulVecLin - (-3 : ℚ) • 1
    [0, 1, 2, 3, 4, 5, 6].map (fun t => finrank ℚ (ker (D ^ t))) =
      [0, 3, 6, 8, 10, 11, 12] := by
  intro M D
  have h (t : ℕ) : finrank ℚ (ker (D ^ t)) = min t 6 + min t 4 + min t 2 := by
    have hsum : (2 : ℚ) + (-5) = -3 := by norm_num
    have eqn := Matrix.finrank_ker_pow_kroneckerSum_jordanBlock 3 4 (2 : ℚ) (-5) t
    dsimp only at eqn
    rw [hsum] at eqn
    change finrank ℚ (ker (D ^ t)) = _ at eqn
    refine eqn.trans ?_
    change (∑ d : Fin 3, min t (3 + 4 - 1 - 2 * d.val)) = _
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  simp_rw [h]; rfl

-- A one-dimensional factor does not split the other block.
example {K : Type*} [Field K] [CharZero K] (a b : K) (s t : ℕ) :
    let M := (jordanBlock 1 a ⊗ₖ (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) K)) +
      ((1 : Matrix (Fin 1) (Fin 1) K) ⊗ₖ jordanBlock (s + 1) b)
    finrank K (ker ((M.mulVecLin - (a + b) • 1) ^ t)) = min t (s + 1) := by
  intro M
  refine (Matrix.finrank_ker_pow_kroneckerSum_jordanBlock 1 (s + 1) a b t).trans ?_
  rw [show min 1 (s + 1) = 1 by omega, Fin.sum_univ_one]; simp

/-- On the two-by-two grid in characteristic two the square vanishes. Its nullity
is therefore four, whereas the characteristic-zero formula at exponent two gives three. -/
example :
    let J := jordanBlock 2 (0 : ZMod 2)
    let I : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let T := ((J ⊗ₖ I) + (I ⊗ₖ J)).mulVecLin
    T ^ 2 = 0 ∧ finrank (ZMod 2) (ker (T ^ 2)) = 4 ∧
      (∑ d : Fin (min 2 2), min 2 (2 + 2 - 1 - 2 * d.val)) = 3 := by
  intro J I T
  have hJ : J * J = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [J, jordanBlock_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : ((J ⊗ₖ I) + (I ⊗ₖ J)) * ((J ⊗ₖ I) + (I ⊗ₖ J)) = 0 := by
    -- Both mixed products equal `J ⊗ₖ J` and cancel in characteristic two.
    simp [add_mul, mul_add, ← Matrix.mul_kronecker_mul, I, hJ]
    ext i j
    exact CharTwo.add_self_eq_zero _
  have hT : T ^ 2 = 0 := by
    change ((J ⊗ₖ I) + (I ⊗ₖ J)).mulVecLin ^ 2 = 0
    rw [pow_two, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hM, Matrix.mulVecLin_zero]
  refine ⟨hT, ?_, ?_⟩
  · rw [hT, ker_zero, finrank_top, Module.finrank_pi]
    simp
  · change (∑ d : Fin 2, min 2 (3 - 2 * d.val)) = 3
    norm_num [Fin.sum_univ_succ]
