/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
import MathlibExt.NumberTheory.EulerPrime
import MathlibExt.NumberTheory.Recurrences.SylvesterModuloFour

/-!
# No Sylvester number is perfect

The Sylvester number `S₀ = 2` is not perfect, and for `n ≥ 1` the Sylvester number `Sₙ` is
congruent to `3` modulo `4` (`sylvester_modEq_three_mod_four`). By Euler's theorem on odd perfect
numbers (`MetaMathlibExt.euler_odd_perfect_form`), an odd perfect number has the form
`q ^ s * m ^ 2` with `q ≡ 1 (mod 4)` and `m` odd, so it is congruent to `1` modulo `4`.

Naciri derives the statement from a stronger congruence for odd perfect numbers; the argument
modulo `4` above suffices.

## References

* Abderrahim Makki Naciri, *A Note on Sylvester's Sequence*, INTEGERS 24
  (2024), Article A117, Corollary 1(c).
  <https://math.colgate.edu/~integers/y117/y117.pdf>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

/-- An odd perfect number is congruent to `1` modulo `4`. -/
private theorem perfect_mod_four_eq_one_of_odd {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    N % 4 = 1 := by
  obtain ⟨q, s, m, -, rfl, hq, -, -⟩ := MetaMathlibExt.euler_odd_perfect_form N hodd hperf
  have hm : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · exact absurd ((he.pow_of_ne_zero two_ne_zero).mul_left (q ^ s))
        (Nat.not_even_iff_odd.mpr hodd)
    · exact ho
  have hq1 : q % 4 = 1 := hq
  have hqs : q ^ s % 4 = 1 := by simp [Nat.pow_mod, hq1]
  have hm2 : m ^ 2 % 4 = 1 := by
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨k, rfl⟩ := hm; omega
    rw [Nat.pow_mod]
    rcases hm4 with h | h <;> rw [h]
  rw [Nat.mul_mod, hqs, hm2]

/-- **No Sylvester number is perfect.** For every natural number $n$, the $n$-th Sylvester number
$S_n$ is not a perfect number.

Source: Abderrahim Makki Naciri, "A Note on Sylvester's Sequence", Corollary 1(c). -/
public theorem sylvester_not_perfect
    (n : ℕ) :
    ¬ (sylvesterNumber n).Perfect := by
  intro hperf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : sylvesterNumber 0 = 2 := rfl
    rw [h0, Nat.perfect_iff_sum_properDivisors two_pos] at hperf
    exact absurd hperf (by decide)
  · have h3 := sylvester_modEq_three_mod_four n hn
    have hodd : Odd (sylvesterNumber n) := Nat.odd_iff.mpr (by omega)
    have h1 := perfect_mod_four_eq_one_of_odd hodd hperf
    omega

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
