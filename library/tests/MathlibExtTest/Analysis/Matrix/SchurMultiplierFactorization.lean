/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SchurMultiplierFactorization
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace MathlibExtTest.Analysis.Matrix.SchurMultiplierFactorization

-- A rectangular multiplier with genuinely complex entries. The phase on the row vector
-- is conjugated, whereas the phase on the column vector is not.
example : let S : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, Complex.I; 0, -Complex.I, 0]
    ∀ X : Matrix (Fin 2) (Fin 3) ℂ, ‖S ⊙ X‖ ≤ ‖X‖ := by
  intro S
  apply (hadamard_contractive_iff_exists_inner S).mpr
  let b := EuclideanSpace.basisFun (Fin 2 ⊕ Fin 3) ℂ
  let a := b (.inl 0); let c := b (.inl 1)
  refine ⟨![a, Complex.I • c], ![a, c, Complex.I • a], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [a, c, b, norm_smul]
  · intro j; fin_cases j <;> simp [a, c, b, norm_smul]
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [S, a, c, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]

-- Every entry has modulus one, but three +1 inner products force the same vector in all four
-- positions. Thus the negative lower-right entry prevents contractivity.
example : let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    ¬ ∀ X : Matrix (Fin 2) (Fin 2) ℂ, ‖S ⊙ X‖ ≤ ‖X‖ := by
  intro S h
  obtain ⟨u, v, hu, hv, e⟩ := (hadamard_contractive_iff_exists_inner S).mp h
  have same (i j) (one : S i j = 1) : u i = v j := by
    have hi := (e i j).symm.trans one
    have n := @norm_sub_sq ℂ _ _ _ _ (u i) (v j)
    rw [hi] at n
    change ‖u i - v j‖ ^ 2 = ‖u i‖ ^ 2 - 2 * (1 : ℝ) + ‖v j‖ ^ 2 at n
    have a := hu i; have b := hv j
    have ua := mul_self_le_mul_self (norm_nonneg (u i)) a
    have vb := mul_self_le_mul_self (norm_nonneg (v j)) b
    apply sub_eq_zero.mp; apply norm_eq_zero.mp; nlinarith [norm_nonneg (u i - v j)]
  have a := same 0 0 rfl
  have b := same 0 1 rfl
  have c := same 1 0 rfl
  have bad := e 1 1; rw [c, ← a, ← b] at bad
  have good := e 0 0; rw [← a] at good
  change (-1 : ℂ) = _ at bad; change (1 : ℂ) = _ at good
  have impossible : (-1 : ℂ) = 1 := bad.trans good.symm
  norm_num at impossible

end MathlibExtTest.Analysis.Matrix.SchurMultiplierFactorization
