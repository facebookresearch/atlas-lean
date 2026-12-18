/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PQDiophantineTuplesComplete

namespace MathlibExtTest.NumberTheory.PQDiophantineTuplesComplete

open MetaMathlibExt

/-- Positive tests for the preserved small-tuple examples. -/
example : IsSDiophantineTuple {2} {1, 3} :=
  isSDiophantineTuple_two_one_three

example : IsSDiophantineTuple {2, 3, 5} {1, 3, 8} :=
  isSDiophantineTuple_two_three_five_one_three_eight

/-- Positive test for `not_exists_sDiophantine_quadruple_of_mod_four_eq_three` with
`p = 3 ≡ 3 (mod 4)` and `q = 5`. -/
example : ¬∃ s : Finset ℕ, s.card = 4 ∧ IsSDiophantineTuple {3, 5} s :=
  not_exists_sDiophantine_quadruple_of_mod_four_eq_three
    Nat.prime_three Nat.prime_five (by decide) (Or.inl rfl)

/-- Positive test for `not_exists_sDiophantine_quadruple_of_mod_four_eq_three` using the second
branch (`q = 7 ≡ 3 (mod 4)`, `p = 5`). -/
example : ¬∃ s : Finset ℕ, s.card = 4 ∧ IsSDiophantineTuple {5, 7} s :=
  not_exists_sDiophantine_quadruple_of_mod_four_eq_three
    Nat.prime_five (by decide) (by decide) (Or.inr rfl)

/-- Positive test for `sDiophantine_quadruple_exponent_cases` at `p = 3`, `q = 5`. -/
example {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {3, 5} {a, b, c, d}) :
    let α₁ := padicValNat 3 (a * b + 1)
    let α₂ := padicValNat 3 (a * c + 1)
    let α₃ := padicValNat 3 (a * d + 1)
    let α₄ := padicValNat 3 (b * c + 1)
    let α₅ := padicValNat 3 (b * d + 1)
    let α₆ := padicValNat 3 (c * d + 1)
    let β₁ := padicValNat 5 (a * b + 1)
    let β₂ := padicValNat 5 (a * c + 1)
    let β₃ := padicValNat 5 (a * d + 1)
    let β₄ := padicValNat 5 (b * c + 1)
    let β₅ := padicValNat 5 (b * d + 1)
    let β₆ := padicValNat 5 (c * d + 1)
    (α₁ = 0 ∧ α₆ = 0 ∧ 0 < α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧
        β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧ β₄ < β₅ ∧ β₅ < β₆) ∨
      (α₁ = 0 ∧ α₆ = 0 ∧ 0 < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧
        β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧ β₅ < β₆) ∨
      (α₂ = 0 ∧ α₅ = 0 ∧ 0 < α₁ ∧ α₁ = α₃ ∧ α₃ ≤ α₄ ∧ α₄ < α₆ ∧
        β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧ β₂ < β₅) ∨
      (α₃ = 0 ∧ α₄ = 0 ∧ 0 < α₁ ∧ α₁ = α₂ ∧ α₂ < α₅ ∧ α₅ < α₆ ∧
        β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧ β₅ < β₄) :=
  sDiophantine_quadruple_exponent_cases Nat.prime_three Nat.prime_five (by decide) rfl
    hab hbc hcd hS

/-- Positive test for `sDiophantine_quadruple_fourteen_cases` at `p = 5`, `q = 13`. -/
example {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hS : IsSDiophantineTuple {5, 13} {a, b, c, d}) :
    let α₁ := padicValNat 5 (a * b + 1)
    let α₂ := padicValNat 5 (a * c + 1)
    let α₃ := padicValNat 5 (a * d + 1)
    let α₄ := padicValNat 5 (b * c + 1)
    let α₅ := padicValNat 5 (b * d + 1)
    let α₆ := padicValNat 5 (c * d + 1)
    let β₁ := padicValNat 13 (a * b + 1)
    let β₂ := padicValNat 13 (a * c + 1)
    let β₃ := padicValNat 13 (a * d + 1)
    let β₄ := padicValNat 13 (b * c + 1)
    let β₅ := padicValNat 13 (b * d + 1)
    let β₆ := padicValNat 13 (c * d + 1)
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₃ < α₆ ∧ α₄ < α₅ ∧ α₆ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₅ < β₆ ∧ β₂ < β₃ ∧ β₆ < β₃) ∨
    (α₁ = α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧
      β₂ < β₃) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₅ ∧ β₁ = β₄ ∧ β₄ = β₅ ∧ β₅ < β₂ ∧ β₂ < β₃ ∧
      β₃ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₃ ∧ α₃ < α₄ ∧ α₄ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₂ = α₅ ∧ α₅ < α₁ ∧ α₁ = α₄ ∧ α₄ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₁ = α₆ ∧ α₆ < α₂ ∧ α₂ = α₅ ∧ α₅ < α₃ ∧ α₅ < α₄ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧ β₁ = β₂ ∧ β₂ < β₅ ∧
      β₅ < β₆) ∨
    (α₂ = α₅ ∧ α₅ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₂ ∧
      β₂ < β₅) ∨
    (α₁ = α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₅ < α₆ ∧ α₂ < α₃ ∧ α₆ < α₃ ∧ β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧
      β₃ < β₆ ∧ β₄ < β₅ ∧ β₆ < β₅) ∨
    (α₁ = α₆ ∧ α₆ < α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧ β₁ = β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧ β₄ < β₅ ∧
      β₅ < β₆) ∨
    (α₁ = α₄ ∧ α₄ = α₅ ∧ α₅ < α₂ ∧ α₂ < α₃ ∧ α₃ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₃ ∧ β₃ < β₄ ∧
      β₄ < β₅) ∨
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₁ ∧ β₁ = β₃ ∧ β₃ < β₄ ∧
      β₄ < β₆) ∨
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₁ ∧ β₁ = β₄ ∧ β₄ < β₃ ∧
      β₃ < β₆) ∨
    (α₃ = α₄ ∧ α₄ < α₁ ∧ α₁ = α₂ ∧ α₂ < α₅ ∧ α₅ < α₆ ∧ β₁ = β₆ ∧ β₆ < β₂ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧
      β₅ < β₄) ∨
    (α₁ = α₆ ∧ α₆ < α₃ ∧ α₃ = α₄ ∧ α₄ < α₂ ∧ α₂ < α₅ ∧ β₂ = β₅ ∧ β₅ < β₃ ∧ β₃ = β₄ ∧ β₄ < β₁ ∧
      β₁ < β₆) :=
  sDiophantine_quadruple_fourteen_cases Nat.prime_five (by decide) (by decide) hab hbc hcd hS

/-- Negative boundary test for `not_exists_sDiophantine_quadruple_of_mod_four_eq_three`:
the cardinality hypothesis `s.card = 4` is sharp — for `p = 3 ≡ 3 (mod 4)` and `q = 2`,
the three-element set `{1, 3, 5}` IS a `{3, 2}`-Diophantine triple (`1*3+1 = 2^2`, `1*5+1 = 2*3`,
`3*5+1 = 2^4`). -/
example : ∃ s : Finset ℕ, s.card = 3 ∧ IsSDiophantineTuple {3, 2} s := by
  refine ⟨{1, 3, 5}, by decide, by decide, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have h4 : (4 : ℕ).primeFactors ⊆ {3, 2} := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
    simp
  have h6 : (6 : ℕ).primeFactors ⊆ {3, 2} := by
    have hmul : (2 * 3 : ℕ).primeFactors = (2 : ℕ).primeFactors ∪ (3 : ℕ).primeFactors :=
      Nat.primeFactors_mul (by norm_num) (by norm_num)
    rw [show (6 : ℕ) = 2 * 3 from rfl, hmul, Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    decide
  have h16 : (16 : ℕ).primeFactors ⊆ {3, 2} := by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
    simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact h4 | exact h6 | exact h16

end MathlibExtTest.NumberTheory.PQDiophantineTuplesComplete
