/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.Sieve

open MetaMathlibExt.PrimitivePairs

-- With no omitted primes the sieve gives the direct two-coordinate estimate.
example {F : Type} [Field F] [Fintype F] (h : 4 ≤ Fintype.card F)
    (hb : ¬ ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1)) :
    √(Fintype.card F) ≤ 2 * 4 ^ (Fintype.card F - 1).primeFactors.card := by
  simpa using sieve_bound h hb (Fintype.card F - 1).primeFactors ∅
    (by simp) (by simp) 0 (by simp) (by simp) (by simp)
