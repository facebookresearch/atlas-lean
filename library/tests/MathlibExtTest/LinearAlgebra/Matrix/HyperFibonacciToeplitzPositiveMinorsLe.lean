/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitzPositiveMinorsLe
import Mathlib.Data.Fin.VecNotation

/-!
# A nonconsecutive minor of the first hyper-Fibonacci sequence

Selecting the two endpoints in both directions tests order two in the three-by-three matrix.
-/

open MetaMathlibExt Matrix

example : ∃ N : ℕ, ∀ n ≥ N, 0 < ((of fun i j : Fin 3 =>
    (generalizedHyperFibonacci 1 0 1 1 (n + i - j) : ℝ)).submatrix
    (![0, 2] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 3)).det := by
  obtain ⟨N, hN⟩ := generalizedHyperFibonacci_toeplitz_positiveMinors_le_viaStrip 1 0 1
    (by decide) (by decide) (by decide) 1 (by decide)
  have h : StrictMono (![0, 2] : Fin 2 → Fin 3) := by
    intro i j hij
    decide +revert
  exact ⟨N, fun n hn => hN n hn 2 (by decide) _ _ h h⟩
