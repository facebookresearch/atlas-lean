/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FinslerStrict
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.FinslerStrict

-- In the semidefinite case the quadratic null cone is exactly the linear kernel, even when B
-- is singular. In particular no invertibility or indefinite-sign assumption is needed.
example {n : Type*} [Fintype n] {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.PosSemidef) :
    (∃ t : ℝ, (A + t • B).PosDef) ↔ ∀ x : n → ℝ, x ≠ 0 → B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x := by
  rw [exists_posDef_add_smul_iff hA hB.isHermitian.isSymm]
  simp only [← hB.dotProduct_mulVec_zero_iff, star_trivial]

-- The indefinite direction diag(1,-1) has two null lines. The pencil test reduces to a sharp
-- scalar condition involving the off-diagonal entry, with equality correctly excluded.
example (a b c : ℝ) : let A := !![a, b; b, c]
    let B := diagonal (![1, -1] : Fin 2 → ℝ)
    (∃ t : ℝ, (A + t • B).PosDef) ↔ 2 * |b| < a + c := by
  intro A B
  have ha : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hb : B.IsSymm := isSymm_diagonal _
  rw [exists_posDef_add_smul_iff ha hb]
  have qa (x : Fin 2 → ℝ) : x ⬝ᵥ A *ᵥ x = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
    simp [A, vecHead, vecTail]; ring
  have qb (x : Fin 2 → ℝ) : x ⬝ᵥ B *ᵥ x = x 0 ^ 2 - x 1 ^ 2 := by
    simp [B, mulVec_diagonal, vec2_dotProduct]; ring
  constructor
  · intro h
    have line (s : ℝ) (hs : s ^ 2 = 1) : 0 < a + 2 * b * s + c := by
      let x : Fin 2 → ℝ := ![1, s]
      have hn : x ≠ 0 := by intro he; have H := congrFun he 0; norm_num [x] at H
      have ht := h x hn (by rw [qb]; simp [x, hs])
      simpa [qa, x, hs] using ht
    have h₁ := line 1 (by norm_num)
    have h₂ := line (-1) (by norm_num)
    rcases le_total 0 b with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith
    · rw [abs_of_nonpos hneg]; linarith
  · intro ht x hn hz
    rw [qb] at hz
    have hsq : x 0 ^ 2 = x 1 ^ 2 := sub_eq_zero.mp hz
    have hx : x 0 ≠ 0 := by
      intro hx; apply hn; funext i; fin_cases i
      · exact hx
      · change x 1 = 0; rw [hx, zero_pow (by decide)] at hsq; nlinarith
    have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx
    have hminus : 0 < a - 2 * b + c := by linarith [le_abs_self b]
    have hplus : 0 < a + 2 * b + c := by linarith [neg_le_abs b]
    rw [qa]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · rw [← he]; nlinarith only [mul_pos hplus hp]
    · have he' : x 1 = -(x 0) := by linarith
      rw [he']; nlinarith only [mul_pos hminus hp]

-- Merely nonnegative values on the null line do not suffice for a semidefinite pencil.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B := diagonal (![1, 0] : Fin 2 → ℝ)
    (∀ x, x ⬝ᵥ B *ᵥ x = 0 → 0 ≤ x ⬝ᵥ A *ᵥ x) ∧ ¬∃ t : ℝ, (A + t • B).PosSemidef := by
  intro A B
  have hB : B.PosSemidef := PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  constructor
  · intro x hx
    have hz : B *ᵥ x = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simpa using hx)
    have h₀ : x 0 = 0 := by simpa [B, mulVec_diagonal] using congrFun hz 0
    simp [A, vecHead, vecTail, h₀]
  · rintro ⟨t, ht⟩
    let u : Fin 2 → ℝ := ![0, 1]
    have h : (A + t • B) *ᵥ u = ![1, 0] := by
      rw [add_mulVec, smul_mulVec]
      ext i; fin_cases i <;> simp [A, B, u, mulVec_diagonal]
    have hz := ht.dotProduct_mulVec_zero_iff (x := u)
    rw [h] at hz
    have he := hz.mp (by norm_num [u, vec2_dotProduct])
    have H := congrFun he 0
    norm_num at H

end MathlibExtTest.LinearAlgebra.Matrix.FinslerStrict
