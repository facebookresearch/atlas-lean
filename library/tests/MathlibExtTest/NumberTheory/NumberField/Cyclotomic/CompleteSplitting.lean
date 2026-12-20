/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.Cyclotomic.CompleteSplitting

open Ideal NumberField IsCyclotomicExtension.Rat

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K]

-- Over 11 there are four primes; over 2 there are not four.
example : ((span {(11 : ℤ)}).primesOver (𝓞 K)).ncard = 4 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := (ncard_primesOver_eq_finrank_iff_modEq_one (n := 5) (p := 11) K (by decide)).2
    (by decide)
  rwa [finrank 5 K, show Nat.totient 5 = 4 by decide] at h

example : ((span {(2 : ℤ)}).primesOver (𝓞 K)).ncard ≠ Module.finrank ℚ K :=
  (ncard_primesOver_eq_finrank_iff_modEq_one (n := 5) (p := 2) K (by decide)).not.mpr (by decide)

#print axioms IsCyclotomicExtension.Rat.ncard_primesOver_eq_totient_div_orderOf
#print axioms IsCyclotomicExtension.Rat.ncard_primesOver_eq_finrank_iff_modEq_one
