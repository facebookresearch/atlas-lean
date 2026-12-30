/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.MatrixSemiInvariantNullCone

/-! # Tests for the matrix left–right null cone -/

open Matrix MvPolynomial

variable (K : Type*) [Field K] [Infinite K]

example (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) : 0 ∈ leftRightNullCone K n m hn hm := by
  intro p hd hp f _
  change p.eval 0 = 0
  simpa only [zero_smul, zero_pow hd.ne', zero_mul] using hp.eval_smul (0 : K) 0

-- At the smallest allowed sizes, the determinant separates the identity from the null cone.
example : (fun _ ↦ 1) ∉ leftRightNullCone K 2 1 le_rfl le_rfl := by
  let p : MvPolynomial (Fin 1 × Fin 2 × Fin 2) K :=
    X (0, 0, 0) * X (0, 1, 1) - X (0, 0, 1) * X (0, 1, 0)
  have heval : (fun Y : Fin 1 → Matrix (Fin 2) (Fin 2) K ↦
      p.eval (fun ⟨i, j, k⟩ ↦ Y i j k)) = fun Y ↦ (Y 0).det := by
    funext Y
    simp [p, det_fin_two]
  have hp : p.IsHomogeneous 2 :=
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
      ((isHomogeneous_X K _).mul (isHomogeneous_X K _))
  have hne : p ≠ 0 := by
    intro h
    have := congrFun heval 1
    simp [h] at this
  intro h
  have hz := h p (by rw [hp.totalDegree hne]; decide) (by rwa [hp.totalDegree hne])
  rw [heval] at hz
  have hdet := hz (by
    intro A B Y
    simp only [det_mul, A.det_coe, (B⁻¹).det_coe, one_mul, mul_one])
  exact one_ne_zero (det_one.symm.trans hdet)
