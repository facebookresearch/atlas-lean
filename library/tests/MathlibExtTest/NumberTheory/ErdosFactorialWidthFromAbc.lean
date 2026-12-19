/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosFactorialWidthFromAbc

open MathlibExt.NumberTheory.ErdosFactorialWidthFromAbc

-- The empty set of admissible widths has infimum zero, but zero is never admissible.
example : factorialWidth 0 = 0 := factorialWidth_eq_zero_iff.mpr (by decide)
example : factorialWidth 1 = 0 := factorialWidth_eq_zero_iff.mpr (by decide)
example (n : ℕ) : ¬ HasWidth n 0 := fun h => Nat.not_succ_le_zero _ h.1
example : 1 ≤ factorialWidth 2 := (factorialWidth_hasWidth 2 le_rfl).1

-- A representation may skip an interior integer while using both endpoints.
example : HasWidth 5 2 :=
  ⟨by decide, 10, {10, 12}, by decide, by decide, by decide, by decide⟩

example (habc : MetaMathlibExt.AbcConjecture) (m : ℕ) :
    {n : ℕ | factorialWidth n = m}.Finite := finite_width_of_abc habc m
