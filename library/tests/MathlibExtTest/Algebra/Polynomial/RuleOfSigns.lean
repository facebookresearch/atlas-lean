/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.RuleOfSigns

/-! # Tests for the parity in Descartes' rule of signs and for multiplication by `X + 1`

* A nonzero real polynomial with one sign change has exactly one positive root, counted with
  multiplicity.
* A nonzero real polynomial whose leading and trailing coefficients have opposite signs has a
  positive root.
* Multiplying by any power of `X + 1` does not increase the number of sign changes.
-/

namespace MathlibExtTest.Algebra.Polynomial.RuleOfSigns

open _root_.Polynomial

example (P : ℝ[X]) (hP : P ≠ 0) (h : P.signVariations = 1) : P.roots.countP (0 < ·) = 1 := by
  obtain ⟨m, hm⟩ := exists_signVariations_eq_roots_countP_pos_add_two_mul hP
  omega

example (P : ℝ[X]) (hP : P ≠ 0) (h : P.leadingCoeff * P.trailingCoeff < 0) :
    0 < P.roots.countP (0 < ·) := by
  have hodd : ¬ Even (P.roots.countP (0 < ·)) := by
    rw [even_roots_countP_pos_iff hP]
    exact not_lt.2 h.le
  rcases Nat.eq_zero_or_pos (P.roots.countP (0 < ·)) with h0 | h0
  · exact absurd (h0 ▸ ⟨0, rfl⟩) hodd
  · exact h0

example (P : ℝ[X]) (n : ℕ) : (((X : ℝ[X]) + 1) ^ n * P).signVariations ≤ P.signVariations := by
  simpa using antitone_signVariations_X_add_one_pow_mul P (Nat.zero_le n)

end MathlibExtTest.Algebra.Polynomial.RuleOfSigns
