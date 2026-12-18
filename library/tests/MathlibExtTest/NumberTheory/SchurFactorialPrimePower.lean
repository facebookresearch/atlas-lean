/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchurFactorialPrimePower
import Mathlib.Tactic

open Finset Polynomial

-- The ordinary truncated exponential of degree nine, not just prime degree.
example : Irreducible (∑ i ∈ range 10, monomial i (1 / (i.factorial : ℚ))) := by
  simpa using schur_factorial_irreducible_prime_power (p := 3) (e := 2) (n := 9)
    (by decide) (by decide) (by decide) (fun _ ↦ 1) (Or.inl rfl) rfl

-- Arbitrary signed middle coefficients and the negative constant are allowed.
example (a : ℕ → ℤ) (h₀ : a 0 = -1) (h₄ : a 4 = 1) :
    Irreducible (∑ i ∈ range 5, monomial i ((a i : ℚ) / i.factorial)) :=
  schur_factorial_irreducible_prime_power (p := 2) (e := 2) (by decide) (by decide) rfl a
    (Or.inr h₀) h₄
