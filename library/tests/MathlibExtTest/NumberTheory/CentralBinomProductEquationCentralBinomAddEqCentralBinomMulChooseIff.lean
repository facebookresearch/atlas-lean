/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddEqCentralBinomMulChooseIff

/-!
# Tests for Allen's theorem on central binomial products
-/

namespace MathlibExtTest.NumberTheory

namespace CentralBinomProductEquationCentralBinomAddEqCentralBinomMulChooseIff

open MetaMathlibExt

example : (1 + 12 : ℕ).centralBinom = (1 : ℕ).centralBinom * (1 + 2 * 12 : ℕ).choose 12 :=
  (centralBinom_add_eq_centralBinom_mul_choose_iff 1 1 12 (by decide) (by decide)).2 ⟨rfl, rfl⟩

example : (1 + 12 : ℕ).centralBinom ≠ (1 : ℕ).centralBinom * (2 + 2 * 12 : ℕ).choose 12 := by
  intro h
  have hx := (centralBinom_add_eq_centralBinom_mul_choose_iff 2 1 12 (by decide) (by decide)).1 h
  omega

example : (3 + 12 : ℕ).centralBinom ≠ (3 : ℕ).centralBinom * (1 + 2 * 12 : ℕ).choose 12 := by
  intro h
  have ha := (centralBinom_add_eq_centralBinom_mul_choose_iff 1 3 12 (by decide) (by decide)).1 h
  omega

example : (4 + 160 : ℕ).centralBinom ≠ (4 : ℕ).centralBinom * (3 + 2 * 160 : ℕ).choose 160 := by
  intro h
  have hx := (centralBinom_add_eq_centralBinom_mul_choose_iff 3 4 160 (by decide) (by decide)).1 h
  omega

end CentralBinomProductEquationCentralBinomAddEqCentralBinomMulChooseIff

end MathlibExtTest.NumberTheory
