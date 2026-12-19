/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovTwoSquares

/-! # Tests for the square correspondence for generalized Markov triples -/

open MetaMathlibExt

-- The squares of the entries of the unit Markov triple form a 2-generalized triple.
example : IsGenMarkovTriple 2 (1 ^ 2) (1 ^ 2) (1 ^ 2) :=
  isGenMarkovTriple_one_one_one 2

-- Independently check a positive square-root triple for the 2-generalized unit triple.
example : ∃ a b c : ℕ, 1 = a ^ 2 ∧ 1 = b ^ 2 ∧ 1 = c ^ 2 ∧ IsGenMarkovTriple 0 a b c :=
  ⟨1, 1, 1, rfl, rfl, rfl, isGenMarkovTriple_one_one_one 0⟩

-- The squares of the entries of `(1, 1, 2)` are `(1, 1, 4)`, which satisfy the `k = 2` equation.
example : (1 : ℕ) ^ 2 + 1 ^ 2 + 4 ^ 2 + 2 * (1 * 4 + 4 * 1 + 1 * 1) = 9 * 1 * 1 * 4 :=
  by decide

example : IsGenMarkovTriple 2 1 1 4 :=
  genMarkovTriple_two_iff_sq.1 1 1 2 isGenMarkovTriple_zero_one_one_two

example (h : IsGenMarkovTriple 2 1 1 4) :
    ∃ a b c : ℕ, 1 = a ^ 2 ∧ 1 = b ^ 2 ∧ 4 = c ^ 2 ∧ IsGenMarkovTriple 0 a b c :=
  genMarkovTriple_two_iff_sq.2 1 1 4 h
