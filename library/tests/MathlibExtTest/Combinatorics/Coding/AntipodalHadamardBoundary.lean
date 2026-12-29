/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.AntipodalHadamardBoundary

/-!
# Order twelve: a sharp nonlinear code

Five cyclic residues in the eleven ordinary positions define the positive entries of a signed
core. Border it by a positive row and column. We verify the sign matrix and the code, including
a specific failure of XOR closure; this is not just a power-of-two Sylvester example.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace AntipodalHadamardBoundaryTest

open MathlibExt.Combinatorics.Coding.AntipodalHadamardBoundary Matrix

/-- **An explicit order-twelve matrix.**
Index by eleven cyclic positions and one extra index. Make its extra row and column all ones.
In the remaining square take entry $+1$ for differences $1,3,4,5,9$ modulo eleven and $-1$
otherwise. The row products in the diagnostic certify the construction directly.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.14, p. 91;
the exercise asks for binary attainment, without prescribing order twelve. Here an explicit
bordered sign matrix of order twelve is built using square residues modulo eleven. -/
@[expose] def twelve : Matrix (Option (Fin 11)) (Option (Fin 11)) ℤ
  | some i, some j => if i-j ∈ ({1,3,4,5,9} : Finset (Fin 11)) then 1 else -1
  | _, _ => 1

private lemma verified : twelve.IsHadamard := by
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro i j; apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    cases i <;> cases j <;> dsimp only [twelve] <;> first | exact Or.inl rfl | split <;> simp
  · ext i j; revert i j; decide +kernel
  · exact IsRegular.of_ne_zero (by decide +kernel)

/-- **Boundary code not closed under binary addition.**
The signed rows of the twelve-by-twelve matrix have cardinality $24$ and minimum distance six.
The rows with cyclic labels zero and one are both codewords, but their bitwise XOR is not.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercises 4.13(2) and 4.14, p. 91;
The exercises ask for a size bound and examples attaining its binary specialization. Here a
particular length-twelve code has 24 words and distance six, and two of its words have a binary
sum outside the code. -/
theorem nonlinear_twelve : let C := signedCode twelve
    C.card = 24 ∧ IsLeast {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d} 6 ∧
      ∃ x ∈ C, ∃ y ∈ C, (fun i ↦ x i ^^ y i) ∉ C := by
  intro C
  obtain ⟨hc, hd⟩ := parameters verified (by decide +kernel)
  let row (a : Fin 11) (j : Option (Fin 11)) := decide (twelve (some a) j = -1)
  have hm a : row a ∈ C := Finset.mem_image.mpr ⟨(some a,false), Finset.mem_univ _, rfl⟩
  refine ⟨by simpa using hc, by simpa using hd, row 0, hm _, row 1, hm _, ?_⟩
  decide +kernel

example : (signedCode (sylvester 3)).card = 16 := by
  simpa using (parameters (sylvester_hadamard 3) (by decide)).1

end AntipodalHadamardBoundaryTest
