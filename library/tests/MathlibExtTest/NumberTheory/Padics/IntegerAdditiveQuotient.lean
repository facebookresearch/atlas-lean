/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Codex
-/
module

import MathlibExt.NumberTheory.Padics.IntegerAdditiveQuotient

/-!
# Tests for the p-adic integer quotient

These examples check division in the quotient and lifts with zero residue.
-/

open PadicInt

example (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun x : IntegerAdditiveQuotient p => n • x) :=
  integerAdditiveQuotient_zsmul_surjective p hn

example (x : IntegerAdditiveQuotient 2) (n : ℕ) :
    ∃ y : ℤ_[2], integerQuotientMap 2 y = x ∧ toZModPow n y = 0 :=
  exists_integerQuotientMap_eq_and_toZModPow_eq_zero 2 x n
