/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.HilbertTenthOverRing

/-! # Tests for Hilbert's tenth problem over a ring -/

namespace CSLibExtTest.Computability.HilbertTenthOverRing

open Cslib.Decidability.HilbertTenth

variable {R : Type*} [CommRing R]

/-- Restricting a coding keeps an element of the subring under the same code. -/
example (E : Coding R) (T : Subring R) (c : ℕ) (x : R) (hx : x ∈ T) (h : E.val c = some x) :
    E.restrictVal T c = some ⟨x, hx⟩ :=
  Coding.restrictVal_eq_some.mpr h

/-- Restricting a coding drops a code whose element lies outside the subring. -/
example (E : Coding R) (T : Subring R) (c : ℕ) (x : R) (hx : x ∉ T) (h : E.val c = some x) :
    E.restrictVal T c = none := by
  simp [Coding.restrictVal, h, hx]

variable (A : Subring R) (E : Coding A)

/-- The one-term input `(1, [([2], c)])` stands for `a * X 0 ^ 2` when `c` codes `a`. -/
example (c : ℕ) (a : A) (h : E.val c = some a) :
    H10Input.poly A E (1, [([2], c)]) = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 := by
  simp [H10Input.poly, h]

/-- A term whose coefficient number is not a code contributes `0`. -/
example (c : ℕ) (h : E.val c = none) : H10Input.poly A E (1, [([2], c)]) = 0 := by
  simp [H10Input.poly, h]

/-- The one-term input with a coded coefficient is an instance. -/
example (c : ℕ) (a : A) (h : E.val c = some a) : H10Input.IsInstance A E (1, [([2], c)]) :=
  ⟨le_rfl, by simp [h]⟩

/-- An input with no unknowns is not an instance. -/
example : ¬ H10Input.IsInstance A E (0, []) := fun h => absurd h.1 (by decide)

/-- A term with the wrong number of exponents is not an instance. -/
example (c : ℕ) : ¬ H10Input.IsInstance A E (1, [([2, 3], c)]) := fun h =>
  absurd (h.2 _ (List.mem_singleton_self _)).1 (by simp)

/-- The input for `a * X 0 ^ 2` is a yes-instance: `X 0 = 0` is a zero. -/
example (c : ℕ) (a : A) (h : E.val c = some a) : H10Input.IsYes A E (1, [([2], c)]) :=
  ⟨fun _ => 0, by simp [H10Input.poly, h]⟩

end CSLibExtTest.Computability.HilbertTenthOverRing
