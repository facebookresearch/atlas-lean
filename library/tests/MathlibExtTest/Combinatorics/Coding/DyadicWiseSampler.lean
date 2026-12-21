/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.DyadicWiseSampler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Biased pairwise independence need not extend to triples

Take two independent two-bit words and their componentwise XOR. Mark the all-zero word in each
position. Two selected words are uniform and independent, but if the first two are zero then
the third must also be zero. The second diagnostic checks the corresponding phenomenon for an
actual affine polynomial evaluated at three distinct labels of the four-element field.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace DyadicWiseSamplerTest

open MathlibExt.Combinatorics.Coding.DyadicWiseSampler Finset

/-- **Four-bit table of biased outputs.**
For a four-bit seed split into two two-bit words, test each for equality to zero and also test
their bitwise sum modulo two for equality to zero. Each event thus has probability $1/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for dyadically biased bounded-wise
independence. Here a four-bit example tests two two-bit words and their binary sum for zero,
each with probability 1/4; the table is a diagnostic, not an example specified by the exercise.
-/
def table (z : Fin 4 → Bool) : Fin 3 → Bool :=
  ![!(z 0 || z 1), !(z 2 || z 3), decide (z 0 = z 2 ∧ z 1 = z 3)]

-- Counts 1,3,3,9 out of sixteen for every ordered pair of distinct labels.
example : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool,
    #{z | table z i = a ∧ table z j = b} = (if a then 1 else 3) * (if b then 1 else 3) := by
  decide +kernel

-- The all-ones triple has mass 1/16 rather than (1/4)^3.
example : #{z | ∀ j : Fin 3, table z j = true} = 1 := by decide +kernel

private abbrev K := GaloisField 2 2
private noncomputable instance : Fintype K := Fintype.ofFinite _
private noncomputable instance : DecidableEq K := Classical.decEq _
private lemma four : Fintype.card K = 4 := Fintype.card_eq_nat_card.trans
  ((GaloisField.card 2 2 (by decide)).trans (by decide))

-- The field sampler has the exact two-label law; there is no seed for the pattern 110,
-- since an affine linear polynomial with two distinct zeros is identically zero.
example (seed : (Fin 4 → Bool) ≃ (Fin 2 → K)) (lab : Fin 3 ↪ K) :
    let X := polynomialBits seed lab {0}
    Biased 2 (1 / 4) X ∧ ∀ z, X z 0 = true → X z 1 = true → X z 2 = true := by
  intro X
  refine ⟨by simpa [four] using polynomial_law seed lab {0}, ?_⟩
  intro z h₀ h₁
  have root (i : Fin 3) : X z i = true ↔ seed z 0 + seed z 1 * lab i = 0 := by
    rw [show X z i = polynomialBits seed lab {0} z i from rfl, polynomialBits_eq]
    simp [Fin.sum_univ_two]
  replace h₀ := (root 0).mp h₀
  replace h₁ := (root 1).mp h₁
  have hm : seed z 1 * (lab 0 - lab 1) = 0 := by rw [mul_sub]; linear_combination h₀ - h₁
  have hz := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr (lab.injective.ne (by decide)))
  apply (root 2).mpr
  simpa [hz] using h₀

end DyadicWiseSamplerTest
