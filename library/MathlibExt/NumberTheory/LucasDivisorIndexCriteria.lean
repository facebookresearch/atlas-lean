/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
import Mathlib.Tactic

/-!
# Lucas divisors in Fibonacci and Lucas sequences

## References

* B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=7),
  JIS 12 (2009), Article 09.8.7, Theorems 15–16, p. 7.
-/

namespace MetaMathlibExt

private theorem double_fib (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucasNumber n := by
  have H := (lucasU_two_mul_and_lucasU_dvd fibonacciLucasParams).1 n
  simp only [lucasU_fibonacciLucasParams, lucasV_fibonacciLucasParams] at H
  exact_mod_cast H

private theorem lucas_bound {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib n < lucasNumber n ∧ 2 < lucasNumber n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = (k + 1) + 1 by omega, lucasNumber_add_one_eq_fib_add_fib]
  have := Nat.fib_pos.mpr (by omega : 0 < k + 1)
  have hl : Nat.fib (k + 1 + 1) < Nat.fib (k + 1 + 2) := Nat.fib_lt_fib_succ (by omega)
  have hb := Nat.fib_mono (by omega : 3 ≤ k + 1 + 2)
  rw [show Nat.fib 3 = 2 by decide] at hb
  constructor <;> omega

/-- **Lucas divisors of Fibonacci numbers.** For $n\ge2$, the Lucas number $L_n$ divides $F_m$
if and only if $2n$ divides $m$.

Source: B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=7),
Theorem 15, p. 7, specialized to nonnegative indices. -/
public theorem lucasNumber_dvd_fib_iff {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    lucasNumber n ∣ Nat.fib m ↔ 2 * n ∣ m := by
  have hd : lucasNumber n ∣ Nat.fib (2 * n) := double_fib n ▸ dvd_mul_left _ _
  constructor
  · intro h
    let g := Nat.gcd (2 * n) m
    have H : lucasNumber n ∣ Nat.fib g := Nat.fib_gcd .. ▸ Nat.dvd_gcd hd h
    have hg : g ∣ 2 * n := Nat.gcd_dvd_left _ _
    by_contra hf
    have hne : g ≠ 2 * n := fun e ↦ hf (e ▸ Nat.gcd_dvd_right (2 * n) m)
    have hpos : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
    have hle : g ≤ n := by
      obtain ⟨q, hq⟩ := hg
      have hq₂ : 2 ≤ q := by by_contra! hh; interval_cases q <;> simp_all
      nlinarith only [hq, Nat.mul_le_mul_left g hq₂]
    have := Nat.le_of_dvd (Nat.fib_pos.mpr hpos) H
    have := Nat.fib_mono hle
    have := (lucas_bound hn).1
    omega
  · exact fun h ↦ hd.trans (Nat.fib_dvd _ _ h)

/-- **Lucas divisors of Lucas numbers.** For $n\ge2$, $L_n$ divides $L_m$ exactly when
$m$ is an odd multiple of $n$.

Source: B. Demirtürk and R. Keskin, [*Integer Solutions of Some Diophantine Equations via Fibonacci and Lucas Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL12/Demirturk/demirturk3.pdf#page=7),
Theorem 16, p. 7, specialized to nonnegative indices. -/
public theorem lucasNumber_dvd_lucasNumber_iff {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    lucasNumber n ∣ lucasNumber m ↔ n ∣ m ∧ Odd (m / n) := by
  constructor
  · intro h
    have hh : 2 * n ∣ 2 * m := (lucasNumber_dvd_fib_iff hn _).mp
      (double_fib m ▸ h.trans (dvd_mul_left ..))
    have hnm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hh
    refine ⟨hnm, Nat.not_even_iff_odd.mp ?_⟩
    intro he
    have hd : 2 * n ∣ m := by
      rw [mul_comm 2 n, ← Nat.dvd_div_iff_mul_dvd hnm]
      exact even_iff_two_dvd.mp he
    have hF := (lucasNumber_dvd_fib_iff hn _).mpr hd
    have hc : (lucasNumber n).Coprime (Nat.fib (m + 1)) :=
      (Nat.fib_coprime_fib_succ m).coprime_dvd_left hF
    have hId : lucasNumber m + Nat.fib m = 2 * Nat.fib (m + 1) := by
      cases m with
      | zero => rfl
      | succ j => rw [lucasNumber_add_one_eq_fib_add_fib, Nat.fib_add_two (n := j)]; omega
    have h₂ := hc.dvd_of_dvd_mul_right (hId ▸ dvd_add h hF)
    have := Nat.le_of_dvd (by decide : 0 < 2) h₂
    have := (lucas_bound hn).2
    omega
  · rintro ⟨hd, ho⟩
    have H := (lucasU_dvd_and_lucasV_dvd_of_dvd fibonacciLucasParams n m hd).2 ho
    simpa only [lucasV_fibonacciLucasParams, Int.natCast_dvd_natCast] using H

end MetaMathlibExt
