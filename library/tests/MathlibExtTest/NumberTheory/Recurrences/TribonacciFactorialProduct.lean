/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.TribonacciFactorialProduct
import MathlibExt.NumberTheory.TribonacciInt

open MetaMathlibExt

-- The forward endpoint has value 4!.
example : (7 : ℤ) ∈ ({-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7} : Finset ℤ) :=
  tribonacci_factorialProduct_index_mem tribonacciInt tribonacciInt_zero tribonacciInt_one
    tribonacciInt_two tribonacciInt_add_three 7 1 (by decide) (fun _ => 4)
    (fun _ => by decide) (by decide)

-- The term at index -9 has absolute value 2! * 2! * 2!.
example : (-9 : ℤ) ∈ ({-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7} : Finset ℤ) :=
  tribonacci_factorialProduct_index_mem tribonacciInt tribonacciInt_zero tribonacciInt_one
    tribonacciInt_two tribonacciInt_add_three (-9) 3 (by decide) (fun _ => 2)
    (fun _ => by decide) (by decide)

-- The omitted index -6 has absolute value 3.
example (k : ℕ) (hk : 0 < k) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    (tribonacciInt (-6)).natAbs ≠ ∏ i, (m i).factorial := by
  intro h
  have he := tribonacci_factorialProduct_index_mem tribonacciInt tribonacciInt_zero
    tribonacciInt_one tribonacciInt_two tribonacciInt_add_three (-6) k hk m hm h
  exact (by decide : (-6 : ℤ) ∉ ({-9, -8, -7, -5, -3, -2, 1, 2, 3, 4, 7} : Finset ℤ)) he
