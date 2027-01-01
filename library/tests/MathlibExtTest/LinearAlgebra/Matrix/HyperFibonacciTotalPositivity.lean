/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciTotalPositivity

/-!
# Tests of hyper-Fibonacci total positivity

Check the two opposite parity specializations and a nonconsecutive minor on the unrestricted
sequence. The latter skips the middle row and column and retains both endpoints.
-/

open MetaMathlibExt Matrix

example : ∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (of fun i j : Fin 3 =>
    (generalizedHyperFibonacci 1 0 1 1 (2 * n + 1 + i - j) : ℝ)) :=
  (hyperPFibonacci_toeplitz_hasPositiveMinors 1 le_rfl 1 le_rfl).1

example : ∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (of fun i j : Fin 3 =>
    (generalizedHyperFibonacci 1 2 1 1 (2 * n + i - j) : ℝ)) :=
  (hyperPLucas_toeplitz_hasPositiveMinors 1 le_rfl 1 le_rfl).1

example : ∃ N : ℕ, ∀ n ≥ N,
    let W := generalizedHyperFibonacci 1 0 1 1
    W (n - 2) * W (n + 2) < W n ^ 2 := by
  let f (u : Fin 2) : Fin 3 := ⟨2 * u.val, by have := u.isLt; omega⟩
  have hf : StrictMono f := fun u v h => Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp h; omega)
  obtain ⟨N, hN⟩ := (hyperPFibonacci_toeplitz_hasPositiveMinors 1 le_rfl 1 le_rfl).2
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn 2 le_rfl f f hf hf
  rw [det_fin_two] at h
  simp [f, sub_pos, sq] at h ⊢
  exact_mod_cast h

-- Parity is necessary: the adjacent even shift gives a negative full determinant.
example : (of fun i j : Fin 3 => generalizedHyperFibonacci 1 0 1 1 (2 + i - j)).det = -1 := by
  rw [det_fin_three]; decide +kernel
