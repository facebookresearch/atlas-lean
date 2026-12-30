/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.SuperFibocatalanExistsNonnegPolyGeneralizedLucasCatalan

/-! # Concrete generalized Lucas Catalan quotient -/

open MathlibExt.NumberTheory.SuperFibocatalanWanted

example : ∃ p : MvPolynomial (Fin 2) ℤ,
    (∀ σ : Fin 2 →₀ ℕ, 0 ≤ p.coeff σ) ∧
    p * (lucasFactorial 2 * lucasFactorial 3 * lucasFactorial 6) =
      lucasFactorial 5 * lucasFactorial 6 ∧
    MvPolynomial.eval (fun _ ↦ 1) p = 15 := by
  obtain ⟨p, hp, hq⟩ := exists_nonneg_poly_generalizedLucasCatalan 2 3
  change p * (lucasFactorial 2 * lucasFactorial 3 * lucasFactorial 6) =
    lucasFactorial 5 * lucasFactorial 6 at hq
  refine ⟨p, hp, hq, ?_⟩
  have h₂ : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have h₃ : Finset.Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  have h₅ : Finset.Icc 1 (5 : ℕ) = {1, 2, 3, 4, 5} := by decide
  have h₆ : Finset.Icc 1 (6 : ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  have he := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ℤ))) hq
  norm_num [lucasFactorial, h₂, h₃, h₅, h₆, lucasPoly] at he
  omega
