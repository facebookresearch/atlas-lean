/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic

/-!
# The fifteen theorem: the hard quaternary escalator number 52

The escalator
`[[1, 0, 0, 0], [0, 2, 0, -1], [0, 0, 2, -1], [0, -1, -1, 7]]`
(determinant 24) is `x² + 2 (y - w / 2)² + 2 (z - w / 2)² + 6 w²`. Its vectors with `w = 0` form
`x² + 2 y² + 2 z²`, which represents every `n ≠ 4 ^ a (8 b + 7)`. Its vectors with `w = 1` take
the values `x² + s² + r² + 6` with `s + r` odd; for `n ≡ 7 (mod 8)`, the number `n - 6 ≡ 1 (mod 8)`
is a sum of three squares exactly one of which is odd, which gives such a vector. Multiples of `4`
reduce to smaller numbers.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

lemma escalator4_052_sub (a b c : ℤ) :
    evalQ (ofList 4 escalator4_052) ![a, b, c, 0] = a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 := by
  simp [evalQ, ofList, escalator4_052, Fin.sum_univ_four]
  ring

lemma escalator4_052_coset (x y r : ℤ) :
    evalQ (ofList 4 escalator4_052) ![x, y, y - r, 1] =
      x ^ 2 + (2 * y - r - 1) ^ 2 + r ^ 2 + 6 := by
  simp [evalQ, ofList, escalator4_052, Fin.sum_univ_four]
  ring

/-- Escalator 52 represents every positive integer. -/
theorem reps_escalator4_052 (T : TernaryFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_052) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have := Represents.sq_mul (ih m (by omega) (by omega)) 2
    push_cast
    convert this using 2
    ring
  by_cases h8 : n % 8 = 7
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_111 (n - 6) (by omega)
      (not_inExc_of_mod (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    simp only [evalQ_diag3_vec, one_mul] at h
    have hn6 : ((n - 6 : ℕ) : ℤ) = n - 6 := by omega
    rw [hn6] at h
    -- exactly one of `a`, `b`, `c` is odd
    have key : ∀ x s r : ℤ, s % 2 = 1 → r % 2 = 0 → x ^ 2 + s ^ 2 + r ^ 2 = n - 6 →
        Represents (ofList 4 escalator4_052) n := by
      intro x s r hs hr he
      obtain ⟨y, hy⟩ : ∃ y, s = 2 * y - r - 1 := ⟨(s + r + 1) / 2, by omega⟩
      refine ⟨![x, y, y - r, 1], ?_⟩
      rw [escalator4_052_coset, ← hy]
      linarith
    have sq8 : ∀ x : ℤ, (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨ (x % 2 = 0 ∧ x ^ 2 % 4 = 0) := by
      intro x
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · exact Or.inr ⟨hx, sq_emod_four_of_even hx⟩
      · exact Or.inl ⟨hx, sq_emod_eight_of_odd hx⟩
    rcases sq8 a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases sq8 b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
      rcases sq8 c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
    · omega
    · omega
    · omega
    · exact key b a c ha hc (by linarith)
    · omega
    · exact key a b c hb hc (by linarith)
    · exact key a c b hc hb (by linarith)
    · omega
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_122 n hn
      (not_inExc_of_mod (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    simp only [evalQ_diag3_vec, one_mul] at h
    exact ⟨![a, b, c, 0], by rw [escalator4_052_sub, h]⟩

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
