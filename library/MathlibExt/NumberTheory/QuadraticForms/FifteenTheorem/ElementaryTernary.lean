/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Basic
public import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare

/-!
# The fifteen theorem: four ternary forms from Legendre's three-square theorem

The forms `x² + y² + z²`, `x² + y² + 2 z²`, `x² + 2 y² + 2 z²` and `x² + 2 y² + 4 z²` represent
every positive integer outside their exceptional sets, by Legendre's three-square theorem and
parity arguments:

* `x² + y² + 2 z² = n` when `2 n = a² + b² + c²`: two of `a, b, c` have the same parity, the
  third is then even, and `x = (a + b) / 2`, `y = (a - b) / 2`, `z = c / 2`;
* `x² + 2 y² + 2 z² = x² + (y + z)² + (y - z)²`;
* `x² + 2 y² + 4 z²`: from `n = a² + b² + 2 c²`, an even `a` or `b` gives the representation at
  once; if both are odd, `a² + b² = 2 (p² + q²)` with `p, q` of opposite parity, and the one of
  them with the parity of `c`, say `q`, gives `2 q² + 2 c² = (q + c)² + (q - c)²` with both
  terms even.

## Main results

* `reps_111`, `reps_112`, `reps_122`, `reps_124`: the four representation theorems.

## References

* A.-M. Legendre, *Essai sur la théorie des nombres*, Duprat, Paris, 1798.
* L. E. Dickson, *Modern Elementary Theory of Numbers*, University of Chicago Press, 1939.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- Legendre's theorem in the form used here: `n` outside `4 ^ a * (8 b + 7)` is a sum of three
integer squares. -/
theorem exists_three_sq_of_not_inExc {n : ℕ} (h : ¬ InExc 2 4 [7, 15] n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  have h' : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
    rintro ⟨a, b, rfl⟩
    refine h ⟨a, 8 * b + 7, by rw [pow_mul]; norm_num, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨x, y, z, hxyz⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n h'
  exact ⟨x, y, z, by exact_mod_cast hxyz⟩

theorem reps_111 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) n := by
  intro n _ h
  obtain ⟨x, y, z, hxyz⟩ := exists_three_sq_of_not_inExc h
  exact reps_diag3 x y z (by linarith)

private theorem reps_122_of_parity {n X Y Z : ℤ} (h : X % 2 = Y % 2)
    (hn : X ^ 2 + Y ^ 2 + Z ^ 2 = n) :
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 2]]) n := by
  obtain ⟨d, rfl⟩ : ∃ d, X = Y + 2 * d := ⟨(X - Y) / 2, by omega⟩
  exact reps_diag3 Z (Y + d) d (by linarith)

theorem reps_122 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 2]]) n := by
  intro n _ h
  obtain ⟨A, B, C, hABC⟩ := exists_three_sq_of_not_inExc h
  have : A % 2 = B % 2 ∨ A % 2 = C % 2 ∨ B % 2 = C % 2 := by omega
  rcases this with h1 | h1 | h1
  · exact reps_122_of_parity h1 hABC
  · exact reps_122_of_parity (Z := B) h1 (by linarith)
  · exact reps_122_of_parity (Z := A) h1 (by linarith)

/-- If `2 n = 4 ^ a * (8 b + 7)` then `n` is in the exceptional set of `x² + y² + 2 z²`. -/
private theorem not_two_mul_of_not_inExc {n : ℕ} (h : ¬ InExc 2 4 [14] n) :
    ¬ InExc 2 4 [7, 15] (2 * n) := by
  rintro ⟨a, c, hnc, hc4, hc16⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc16
  rcases a with _ | a
  · omega
  · refine h ⟨a, 2 * c, ?_, by omega, by simp; omega⟩
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, pow_add] at hnc
    linarith

private theorem exists_112 {n : ℕ} (h : ¬ InExc 2 4 [14] n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n := by
  obtain ⟨A, B, C, hABC⟩ := exists_three_sq_of_not_inExc (not_two_mul_of_not_inExc h)
  push_cast at hABC
  have key : ∀ X Y Z : ℤ, X % 2 = Y % 2 → X ^ 2 + Y ^ 2 + Z ^ 2 = 2 * (n : ℤ) →
      ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n := by
    intro X Y Z hXY hn
    obtain ⟨d, rfl⟩ : ∃ d, X = Y + 2 * d := ⟨(X - Y) / 2, by omega⟩
    obtain ⟨e, he | he⟩ := Int.even_or_odd' Z
    · subst he
      exact ⟨Y + d, d, e, by linarith⟩
    · subst he
      have : 2 * (Y ^ 2 + 2 * Y * d + 2 * d ^ 2 + 2 * e ^ 2 + 2 * e) + 1 = 2 * (n : ℤ) := by
        linarith
      omega
  have : A % 2 = B % 2 ∨ A % 2 = C % 2 ∨ B % 2 = C % 2 := by omega
  rcases this with h1 | h1 | h1
  · exact key A B C h1 hABC
  · exact key A C B h1 (by linarith)
  · exact key B C A h1 (by linarith)

theorem reps_112 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [14] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 2]]) n := by
  intro n _ h
  obtain ⟨x, y, z, hxyz⟩ := exists_112 h
  exact reps_diag3 x y z (by linarith)

private theorem reps_124_of_parity {n s r C : ℤ} (h : r % 2 = C % 2)
    (hn : 2 * s ^ 2 + 2 * r ^ 2 + 2 * C ^ 2 = n) :
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 4]]) n := by
  obtain ⟨e, rfl⟩ : ∃ e, r = C + 2 * e := ⟨(r - C) / 2, by omega⟩
  exact reps_diag3 (2 * C + 2 * e) s e (by linarith)

theorem reps_124 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [14] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 4]]) n := by
  intro n _ h
  obtain ⟨A, B, C, hABC⟩ := exists_112 h
  obtain ⟨s, hs | hs⟩ := Int.even_or_odd' B
  · subst hs
    exact reps_diag3 A C s (by linarith)
  obtain ⟨s', hs' | hs'⟩ := Int.even_or_odd' A
  · subst hs'
    exact reps_diag3 B C s' (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, A = B + 2 * d := ⟨(A - B) / 2, by omega⟩
  subst hd
  by_cases hp : (B + d) % 2 = C % 2
  · exact reps_124_of_parity (s := d) (C := C) hp (by linarith)
  · exact reps_124_of_parity (s := B + d) (r := d) (C := C) (by omega) (by linarith)

end MathlibExt.NumberTheory.FifteenTheorem
