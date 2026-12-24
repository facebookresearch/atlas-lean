/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.CyclotomicMonicIntegerCoefficients

/-! # Tests for the cyclotomic polynomial with integer coefficients -/

open Polynomial MathlibExt.FieldTheory

namespace MathlibExtTest.FieldTheory.CyclotomicMonicIntegerCoefficients

-- The twelfth cyclotomic polynomial has degree `φ(12) = 4`.
example : (cyclotomic' 12 ℂ).natDegree = 4 :=
  (cyclotomic'_complex_monic_natDegree_totient_int_coeff 12 (by norm_num)).2.1.trans (by decide)

-- Every cyclotomic polynomial of positive index has integer coefficients.
example (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : ∃ m : ℤ, (cyclotomic' n ℂ).coeff k = m := by
  obtain ⟨-, -, P, hP⟩ := cyclotomic'_complex_monic_natDegree_totient_int_coeff n hn
  exact ⟨P.coeff k, by rw [← hP, coeff_map, eq_intCast]⟩

end MathlibExtTest.FieldTheory.CyclotomicMonicIntegerCoefficients
