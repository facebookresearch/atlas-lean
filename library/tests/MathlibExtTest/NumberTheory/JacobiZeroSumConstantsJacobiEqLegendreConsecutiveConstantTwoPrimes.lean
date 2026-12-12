/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstantTwoPrimes

/-!
# Tests for the consecutive Jacobi–Legendre constant

The prime pair seven and eleven exercises the six-term upper bound and the
five-term obstruction with either prime distinguished.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7
(arXiv:2111.14477), Theorem 36 (`jis-2024-24.1.7-thm-36`).
-/

namespace MathlibExtTest.NumberTheory
namespace JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstantTwoPrimes


open MetaMathlibExt

set_option quotPrecheck false in
/-- A nonempty interval with Jacobi–Legendre weights and zero weighted sum. -/
local notation "ZeroInterval" p:max x:max =>
  ∃ s t : Fin 6, s ≤ t ∧ ∃ a : Fin 6 → ZMod 77,
    (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet 77 p) ∧
      ∑ i ∈ Finset.Icc s t, a i * x i = 0

example (x : Fin 6 → ZMod 77) : ZeroInterval 7 x := by
  exact (jacobi_eq_legendre_consecutive_constant_two_primes 7 11
    (by decide) (by decide) (by decide) (by decide) (by decide)).1.2 x

example (x : Fin 6 → ZMod 77) : ZeroInterval 11 x := by
  exact (jacobi_eq_legendre_consecutive_constant_two_primes 11 7
    (by decide) (by decide) (by decide) (by decide) (by decide)).1.2 x

example : ∃ x : Fin 5 → ZMod 77, ∀ s t : Fin 5, s ≤ t →
    ∀ a : Fin 5 → ZMod 77, (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet 77 7) →
      ∑ i ∈ Finset.Icc s t, a i * x i ≠ 0 := by
  by_contra! h
  have hle : 6 ≤ 5 := (jacobi_eq_legendre_consecutive_constant_two_primes 7 11
    (by decide) (by decide) (by decide) (by decide) (by decide)).2
      ⟨by decide, h⟩
  exact (by decide : ¬(6 : ℕ) ≤ 5) hle

example : ∃ x : Fin 5 → ZMod 77, ∀ s t : Fin 5, s ≤ t →
    ∀ a : Fin 5 → ZMod 77, (∀ i ∈ Finset.Icc s t, a i ∈ jacobiEqSet 77 11) →
      ∑ i ∈ Finset.Icc s t, a i * x i ≠ 0 := by
  by_contra! h
  have hle : 6 ≤ 5 := (jacobi_eq_legendre_consecutive_constant_two_primes 11 7
    (by decide) (by decide) (by decide) (by decide) (by decide)).2
      ⟨by decide, h⟩
  exact (by decide : ¬(6 : ℕ) ≤ 5) hle

end JacobiZeroSumConstantsJacobiEqLegendreConsecutiveConstantTwoPrimes
end MathlibExtTest.NumberTheory
