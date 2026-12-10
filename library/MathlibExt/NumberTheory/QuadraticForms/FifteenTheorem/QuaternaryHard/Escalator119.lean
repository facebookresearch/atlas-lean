/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.QuaternaryHard.Basic

/-!
# The fifteen theorem: the hard quaternary escalator number 119

The escalator
`[[1, 0, 0, 0], [0, 2, 0, 0], [0, 0, 4, -2], [0, 0, -2, 13]]`
(determinant 96) is `x² + 2 y² + (2 z - w)² + 12 w²`. Its vectors with `w = 0` form
`x² + 2 y² + 4 z²`, which represents every `n ≠ 4 ^ a (16 b + 14)`. Its vectors with `w = 1`
take the values `x² + 2 y² + u² + 12` with `u` odd. For `n ≡ 14 (mod 16)`, the number
`n - 12 ≡ 2 (mod 16)` is represented by `x² + u² + 2 y²`; if both `x` and `u` are even, the
automorphism `(x, u, y) ↦ (y + (x - u) / 2, y - (x - u) / 2, (x + u) / 2)` produces an odd `u`.
Multiples of `4` reduce to smaller numbers.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard

lemma escalator4_119_sub (a b c : ℤ) :
    evalQ (ofList 4 escalator4_119) ![a, b, c, 0] = a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 := by
  simp [evalQ, ofList, escalator4_119, Fin.sum_univ_four]
  ring

lemma escalator4_119_coset (x y z : ℤ) :
    evalQ (ofList 4 escalator4_119) ![x, y, z, 1] = x ^ 2 + 2 * y ^ 2 + (2 * z - 1) ^ 2 + 12 := by
  simp [evalQ, ofList, escalator4_119, Fin.sum_univ_four]
  ring

/-- Escalator 119 represents every positive integer. -/
theorem reps_escalator4_119 (T : TernaryFacts) {n : ℕ} (hn : 0 < n) :
    Represents (ofList 4 escalator4_119) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have := Represents.sq_mul (ih m (by omega) (by omega)) 2
    push_cast
    convert this using 2
    ring
  by_cases h16 : n % 16 = 14
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_112 (n - 12) (by omega)
      (not_inExc_of_mod (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    simp only [evalQ_diag3_vec, one_mul] at h
    have hn12 : ((n - 12 : ℕ) : ℤ) = n - 12 := by omega
    rw [hn12] at h
    have key : ∀ x u y : ℤ, u % 2 = 1 → x ^ 2 + u ^ 2 + 2 * y ^ 2 = n - 12 →
        Represents (ofList 4 escalator4_119) n := by
      intro x u y hu he
      obtain ⟨z, hz⟩ : ∃ z, u = 2 * z - 1 := ⟨(u + 1) / 2, by omega⟩
      refine ⟨![x, y, z, 1], ?_⟩
      rw [escalator4_119_coset, ← hz]
      linarith
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · rcases Int.emod_two_eq_zero_or_one a with ha | ha
      · -- both even: `c` is odd, and `a / 2 ≡ b / 2 (mod 2)`
        obtain ⟨p, rfl⟩ : ∃ p, a = 2 * p := ⟨a / 2, by omega⟩
        obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
        have hc : c % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one c with hc | hc
          · have := sq_emod_four_of_even hc
            have e : (2 * p) ^ 2 + (2 * q) ^ 2 + 2 * c ^ 2 = 4 * (p ^ 2 + q ^ 2) + 2 * c ^ 2 := by
              ring
            omega
          · exact hc
        have hc8 := sq_emod_eight_of_odd hc
        have hpq : (p - q) % 2 = 0 := by
          have e : (2 * p) ^ 2 + (2 * q) ^ 2 + 2 * c ^ 2 = 4 * (p ^ 2 + q ^ 2) + 2 * c ^ 2 := by
            ring
          rcases Int.emod_two_eq_zero_or_one p with hp | hp <;>
            rcases Int.emod_two_eq_zero_or_one q with hq | hq
          · omega
          · have := sq_emod_four_of_even hp; have := sq_emod_four_of_odd hq; omega
          · have := sq_emod_four_of_odd hp; have := sq_emod_four_of_even hq; omega
          · omega
        exact key (c + (p - q)) (c - (p - q)) (p + q) (by omega) (by rw [← h]; ring)
      · exact key b a c ha (by linarith)
    · exact key a b c hb h
  · obtain ⟨a, b, c, h⟩ := reps_three_iff.mp (T.reps_124 n hn
      (not_inExc_of_mod (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)))
    simp only [evalQ_diag3_vec, one_mul] at h
    exact ⟨![a, b, c, 0], by rw [escalator4_119_sub, h]⟩

end MathlibExt.NumberTheory.FifteenTheorem.QuaternaryHard
