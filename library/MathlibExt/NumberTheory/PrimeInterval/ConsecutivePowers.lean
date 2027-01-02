/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.PrimeInterval.Breusch
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primes between consecutive 155th powers

For every natural number $n \ge 1$ there is a prime $p$ with $n^{155} < p < (n + 1)^{155}$
(`exists_prime_between_pow_155`).
-/

namespace MetaMathlibExt

/-- If $9a \le 8b$, $bc \le ad$ and $a > 0$, then $9c \le 8d$. -/
private lemma nine_mul_le_eight_mul_of_ratio {a b c d : ℕ} (ha : 0 < a) (hab : 9 * a ≤ 8 * b)
    (hcd : b * c ≤ a * d) : 9 * c ≤ 8 * d := by
  refine Nat.le_of_mul_le_mul_right ?_ ha
  calc 9 * c * a = c * (9 * a) := by ring
    _ ≤ c * (8 * b) := Nat.mul_le_mul_left c hab
    _ = 8 * (b * c) := by ring
    _ ≤ 8 * (a * d) := Nat.mul_le_mul_left 8 hcd
    _ = 8 * d * a := by ring

/-- For natural numbers $n \le 1315$, $9 n^{155} \le 8 (n + 1)^{155}$. -/
private lemma nine_mul_pow_155_le_of_le_1315 {n : ℕ} (hn : n ≤ 1315) :
    9 * n ^ 155 ≤ 8 * (n + 1) ^ 155 := by
  have hnum : 9 * 1315 ^ 155 ≤ 8 * 1316 ^ 155 := by norm_num
  have hlin : 1316 * n ≤ 1315 * (n + 1) := by omega
  have hpow : 1316 ^ 155 * n ^ 155 ≤ 1315 ^ 155 * (n + 1) ^ 155 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hlin 155
  exact nine_mul_le_eight_mul_of_ratio (by positivity) hnum hpow

/-- For $1 \le n \le 1315$ there is a prime $p$ with $n^{155} < p < (n + 1)^{155}$. -/
private lemma exists_prime_between_pow_155_of_le_1315 (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 1315) :
    ∃ p : ℕ, p.Prime ∧ n ^ 155 < p ∧ p < (n + 1) ^ 155 := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
  have hx : (48 : ℝ) ≤ (n : ℝ) ^ 155 := by
    have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
    calc (48 : ℝ) ≤ 2 ^ 155 := by norm_num
      _ ≤ (n : ℝ) ^ 155 := pow_le_pow_left₀ (by norm_num) h2' 155
  obtain ⟨p, hp, hlo, hhi⟩ := MathlibExt.NumberTheory.BreuschWanted.breusch_prime_interval _ hx
  have hratio : (9 : ℝ) * (n : ℝ) ^ 155 ≤ 8 * ((n : ℝ) + 1) ^ 155 := by
    exact_mod_cast nine_mul_pow_155_le_of_le_1315 hn'
  refine ⟨p, hp, by exact_mod_cast hlo, ?_⟩
  have : (p : ℝ) < ((n : ℝ) + 1) ^ 155 := by linarith
  exact_mod_cast this

/-- **Cully-Hugill's theorem for 155th powers.** For every natural number $n \ge 1$ there is a
prime $p$ with $n^{155} < p < (n + 1)^{155}$.

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 6 (Cully-Hugill) (`jis-2024-24.1.2-thm-6`). -/
public theorem exists_prime_between_pow_155 (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 155 < p ∧ p < (n + 1) ^ 155 := by
  rcases le_or_gt n 1315 with h | h
  · exact exists_prime_between_pow_155_of_le_1315 n hn h
  · exact exists_prime_between_pow_155_of_1316_le' n h

end MetaMathlibExt
