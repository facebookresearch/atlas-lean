/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix MetaMathlibExt

-- With a single coefficient, the companion matrix gives the geometric sequence.
example (a : ℤ) (n : ℕ) :
    a ^ n = ((Matrix.of fun _ _ : Fin 1 => a) ^ n *ᵥ fun _ => 1) 0 := by
  have h := linearRecurrence_eq_companion_pow 0 (fun _ => a) (fun k => a ^ k)
    (pow_zero a) (fun m _ => by simp [pow_succ']) n
  simpa [Fin.fin_one_eq_zero] using h

-- Distinct, signed coefficients check the order of the last row, with S(1) = 3.
example (n : ℕ) : 2 * (n : ℤ) + 1 = ((!![0, 1; -1, 2] : Matrix _ _ ℤ) ^ n *ᵥ ![1, 3]) 0 := by
  have h := linearRecurrence_eq_companion_pow 1 ![2, -1] (fun k => 2 * (k : ℤ) + 1)
    (by decide) (fun m hm => by
      simp [Fin.sum_univ_two, Nat.cast_sub hm]
      omega) n
  rw [single_one_dotProduct] at h
  convert h using 1
  congr 3 <;> decide

-- A nonbinary digit ends the accumulated run, and the final run is still emitted.
example : bitRunLengths [1, 2, 0, 1] 2 = [3, 1] := by
  norm_num [bitRunLengths_cons, bitRunLengths_nil]

-- Reading 11011 from the low end gives two separate runs of length two.
example (S : ℕ → ℤ) : runLengthTransform S 27 = S 2 * S 2 := by
  have hd : Nat.digits 2 27 = [1, 1, 0, 1, 1] := by decide
  rw [runLengthTransform_eq_prod, hd]
  norm_num [bitRunLengths_cons, bitRunLengths_nil]

-- Compute the binomial side directly, using run weights 1, 2, 1, 3 for lengths 1–4.
-- The input 123 is 1111011 in binary: its unequal runs contribute 3 and 2.
set_option maxRecDepth 4096 in
example : [0, 1, 3, 7, 15, 27, 123].map (fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * n - k) * n.choose k) % 2) =
      [1, 1, 2, 1, 3, 4, 6] := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

-- As a client, derive the sum at 27 from the two runs of length two.
example : (∑ k ∈ Finset.range 28, ((27 + 2 * k).choose (54 - k) * (27 : ℕ).choose k) % 2) = 4 := by
  have hd : Nat.digits 2 27 = [1, 1, 0, 1, 1] := by decide
  have h := runLengthTransform_choose_add_two_mul_two_mul_sub_lucas 27
  rw [runLengthTransform_eq_prod, hd] at h
  norm_num [bitRunLengths_cons, bitRunLengths_nil, lucasNumber_zero] at h
  exact_mod_cast h
