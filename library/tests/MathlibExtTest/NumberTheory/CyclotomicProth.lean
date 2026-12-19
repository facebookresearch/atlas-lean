/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicProth

open Polynomial

-- A cubic nonresidue in the prime field of order 19.
example : (cyclotomic 3 (ZMod 19)).eval ((2 : ZMod 19) ^ 6) = 0 := by
  apply (NumberTheory.cyclotomic_proth_iff (N := 19) (K := 2) (e := 1)
    Nat.prime_three (by decide) (by decide) rfl 2).mpr
  exact ⟨by decide, by decide⟩

#print axioms NumberTheory.cyclotomic_proth_iff
