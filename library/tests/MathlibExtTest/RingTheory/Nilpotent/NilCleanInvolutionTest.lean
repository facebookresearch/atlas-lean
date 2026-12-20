/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.RingTheory.Nilpotent.NilCleanInvolution

/-- The upper triangular involution over `ZMod 2` differs from the identity. -/
private theorem unipotent_matrix_involution :
    let a : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
    a ^ 2 = 1 ∧ a ≠ 1 ∧ IsNilpotent (a - 1) := by
  dsimp only
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
  let q : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
  have ha : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2 = 1 := by
    rw [pow_two, Matrix.mul_fin_two, Matrix.one_fin_two]
    decide
  have he : IsIdempotentElem e := by
    rw [show e = 1 from Matrix.one_fin_two.symm]
    exact IsIdempotentElem.one
  have hq : IsNilpotent q := ⟨2, by
    dsimp only [q]
    rw [pow_two, Matrix.mul_fin_two]
    decide⟩
  have haeq : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = e + q := by
    decide
  refine ⟨ha, ?_, (eq_one_and_isNilpotent_sub_one_of_sq_eq_one_of_eq_add ha he hq haeq).2⟩
  rw [Matrix.one_fin_two]
  decide

/-- The integer involution `-1` admits no idempotent-plus-nilpotent decomposition. -/
private theorem neg_one_involution_not_nil_clean :
    (-1 : ℤ) ^ 2 = 1 ∧
      ¬ ∃ e q : ℤ, IsIdempotentElem e ∧ IsNilpotent q ∧ -1 = e + q := by
  have ha : (-1 : ℤ) ^ 2 = 1 := by decide
  refine ⟨ha, ?_⟩
  rintro ⟨e, q, he, hq, haeq⟩
  have he' := (eq_one_and_isNilpotent_sub_one_of_sq_eq_one_of_eq_add ha he hq haeq).1
  have hq' := hq.eq_zero
  rw [he', hq', add_zero] at haeq
  exact (by decide : (-1 : ℤ) ≠ 1) haeq
