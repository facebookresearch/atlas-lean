/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Barrett reduction

Barrett reduction computes `x mod m` for a `k`-digit modulus `m` in a radix `b > 3` and an
input `x < b ^ (2 * k)` without dividing by `m`: with the precomputed constant
`μ = ⌊b ^ (2 * k) / m⌋`, the quotient estimate `q₃ = ⌊⌊x / b ^ (k - 1)⌋ * μ / b ^ (k + 1)⌋`
needs only divisions by powers of `b`, which are shifts of the base-`b` representation. The
estimate is never too large and at most two too small, so `x - q₃ * m` lies in `[0, 3 * m)`; it
can be computed from residues modulo `b ^ (k + 1)`, and at most two subtractions of `m` turn it
into `x mod m`.

All quantities are natural numbers, and `/` and `%` on them are floor division and remainder.
The subtractions in the statement are exact: its inequalities make each subtrahend at most the
minuend. The residue identity is stated in `ℤ`, where `%` is the remainder in `[0, n)` for a
positive modulus `n`.

## Main statements

* `Cslib.Algorithms.Lean.BarrettReduction.quotient_estimate`: the quotient estimate `q₃` lies
  between `⌊x / m⌋ - 2` and `⌊x / m⌋`, and its consequences for the reduction.

## References

* Alfred J. Menezes, Paul C. van Oorschot and Scott A. Vanstone, *Handbook of Applied
  Cryptography*, CRC Press (1996), Chapter 14, §14.3.3: Algorithm 14.42, Fact 14.43 and
  Note 14.44.
-/

set_option autoImplicit false

public section

namespace Cslib.Algorithms.Lean.BarrettReduction

/- `b ^ (2 * k)` splits as `b ^ (k - 1) * b ^ (k + 1)` once `k ≥ 1`. -/
private theorem pow_two_mul_eq {b k : ℕ} (hk : 1 ≤ k) :
    b ^ (2 * k) = b ^ (k - 1) * b ^ (k + 1) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/- The estimate is never too large: `q₃ * m ≤ x`. -/
private theorem quotient_mul_le {b k m x μ q₁ q₃ : ℕ} (hb : 0 < b) (hk : 1 ≤ k)
    (hμ : μ = b ^ (2 * k) / m) (hq₁ : q₁ = x / b ^ (k - 1))
    (hq₃ : q₃ = q₁ * μ / b ^ (k + 1)) :
    q₃ * m ≤ x := by
  have hD := pow_two_mul_eq (b := b) hk
  have h₁ : q₃ * b ^ (k + 1) ≤ q₁ * μ := by
    rw [hq₃]
    exact Nat.div_mul_le_self _ _
  have h₂ : q₁ * b ^ (k - 1) ≤ x := by
    rw [hq₁]
    exact Nat.div_mul_le_self _ _
  have h₃ : μ * m ≤ b ^ (2 * k) := by
    rw [hμ]
    exact Nat.div_mul_le_self _ _
  refine Nat.le_of_mul_le_mul_right (c := b ^ (2 * k)) ?_ (Nat.pow_pos hb)
  calc q₃ * m * b ^ (2 * k) = q₃ * b ^ (k + 1) * (m * b ^ (k - 1)) := by rw [hD]; ring
    _ ≤ q₁ * μ * (m * b ^ (k - 1)) := Nat.mul_le_mul_right _ h₁
    _ = q₁ * b ^ (k - 1) * (μ * m) := by ring
    _ ≤ x * b ^ (2 * k) := Nat.mul_le_mul h₂ h₃

/- The estimate is at most two too small: `x < (q₃ + 3) * m`. -/
private theorem lt_add_three_mul {b k m x μ q₁ q₃ : ℕ} (hb : 0 < b) (hk : 1 ≤ k)
    (hm : b ^ (k - 1) ≤ m) (hx : x < b ^ (2 * k)) (hμ : μ = b ^ (2 * k) / m)
    (hq₁ : q₁ = x / b ^ (k - 1)) (hq₃ : q₃ = q₁ * μ / b ^ (k + 1)) :
    x < (q₃ + 3) * m := by
  have hD := pow_two_mul_eq (b := b) hk
  have hB : 0 < b ^ (k - 1) := Nat.pow_pos hb
  have hC : 0 < b ^ (k + 1) := Nat.pow_pos hb
  have hm₀ : 0 < m := Nat.lt_of_lt_of_le hB hm
  -- Each floor is less than one more than its quotient.
  have h₁ : x < b ^ (k - 1) * (q₁ + 1) := by
    rw [hq₁]
    exact Nat.lt_mul_div_succ x hB
  have h₂ : b ^ (2 * k) < m * (μ + 1) := by
    rw [hμ]
    exact Nat.lt_mul_div_succ _ hm₀
  have h₃ : q₁ * μ + 1 ≤ b ^ (k + 1) * (q₃ + 1) := by
    rw [hq₃]
    exact Nat.lt_mul_div_succ _ hC
  -- Both factors of `q₁ * μ` are at most `b ^ (k + 1)`.
  have h₄ : q₁ + 1 ≤ b ^ (k + 1) := by
    rw [hq₁]
    exact Nat.div_lt_of_lt_mul (hD ▸ hx)
  have h₅ : μ ≤ b ^ (k + 1) := by
    rw [hμ]
    calc b ^ (2 * k) / m ≤ b ^ (2 * k) / b ^ (k - 1) := Nat.div_le_div_left hm hB
      _ = b ^ (k + 1) := by rw [hD, Nat.mul_div_cancel_left _ hB]
  have h₆ : (q₁ + 1) * (μ + 1) ≤ b ^ (k + 1) * (q₃ + 3) := by linarith
  have key : x * b ^ (2 * k) < (q₃ + 3) * m * b ^ (2 * k) := by
    calc x * b ^ (2 * k) < b ^ (k - 1) * (q₁ + 1) * (m * (μ + 1)) := Nat.mul_lt_mul'' h₁ h₂
      _ = b ^ (k - 1) * m * ((q₁ + 1) * (μ + 1)) := by ring
      _ ≤ b ^ (k - 1) * m * (b ^ (k + 1) * (q₃ + 3)) := Nat.mul_le_mul_left _ h₆
      _ = (q₃ + 3) * m * b ^ (2 * k) := by rw [hD]; ring
  exact Nat.lt_of_mul_lt_mul_right key

/-- **Barrett reduction estimates the quotient within two.** Let $b > 3$ and $k \ge 1$ be natural
numbers, let $m$ be a natural number with $b^{k-1} \le m < b^k$ (a positive integer with exactly
$k$ base-$b$ digits), and let $x$ be a positive natural number with $x < b^{2k}$. Put
$\mu = \lfloor b^{2k}/m \rfloor$, $q_1 = \lfloor x/b^{k-1} \rfloor$ and
$q_3 = \lfloor q_1\mu/b^{k+1} \rfloor$, and write $Q = \lfloor x/m \rfloor$ and $R = x \bmod m$, so
that $x = Qm + R$ with $0 \le R < m$. Then:

* $Q \le q_3 + 2$ and $q_3 \le Q$, that is, $Q - 2 \le q_3 \le Q$ in the integers;
* $q_3 m \le x$, and $x - q_3 m = (Q - q_3)m + R$, where both natural-number subtractions are
  exact since $q_3 m \le x$ and $q_3 \le Q$;
* $x - q_3 m < 3m$ and $3m < b^{k+1}$;
* $x - q_3 m = ((x \bmod b^{k+1}) - (q_3 m \bmod b^{k+1})) \bmod b^{k+1}$, computed in the
  integers with the remainder taken in $[0, b^{k+1})$, so $x - q_3 m$ is determined by
  $x \bmod b^{k+1}$ and $q_3 m \bmod b^{k+1}$;
* some $j \le 2$ has $jm \le x - q_3 m$ and $x - q_3 m - jm = x \bmod m$, so at most two
  subtractions of $m$ turn $x - q_3 m$ into $x \bmod m$.

Source: Menezes, van Oorschot and Vanstone, *Handbook of Applied Cryptography* (1996),
§14.3.3: Algorithm 14.42, Fact 14.43 and Note 14.44. -/
theorem quotient_estimate {b k m x μ q₁ q₃ : ℕ} (hb : 3 < b) (hk : 1 ≤ k)
    (hm : b ^ (k - 1) ≤ m) (hm' : m < b ^ k) (_hx₀ : 0 < x) (hx : x < b ^ (2 * k))
    (hμ : μ = b ^ (2 * k) / m) (hq₁ : q₁ = x / b ^ (k - 1))
    (hq₃ : q₃ = q₁ * μ / b ^ (k + 1)) :
    x / m ≤ q₃ + 2 ∧ q₃ ≤ x / m ∧
      q₃ * m ≤ x ∧ x - q₃ * m = (x / m - q₃) * m + x % m ∧
      x - q₃ * m < 3 * m ∧ 3 * m < b ^ (k + 1) ∧
      (x : ℤ) - q₃ * m = ((x : ℤ) % b ^ (k + 1) - q₃ * m % b ^ (k + 1)) % b ^ (k + 1) ∧
      ∃ j ≤ 2, j * m ≤ x - q₃ * m ∧ x - q₃ * m - j * m = x % m := by
  have hb₀ : 0 < b := by omega
  have hm₀ : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos hb₀) hm
  have hle : q₃ * m ≤ x := quotient_mul_le hb₀ hk hμ hq₁ hq₃
  have hlt : x < (q₃ + 3) * m := lt_add_three_mul hb₀ hk hm hx hμ hq₁ hq₃
  have hQ : q₃ ≤ x / m := (Nat.le_div_iff_mul_le hm₀).2 hle
  have hQ' : x / m ≤ q₃ + 2 := by
    have := (Nat.div_lt_iff_lt_mul hm₀).2 hlt
    omega
  have hdiv := Nat.div_add_mod' x m
  have hR : x % m < m := Nat.mod_lt _ hm₀
  have hQm : q₃ * m ≤ x / m * m := Nat.mul_le_mul_right _ hQ
  have hsub : x - q₃ * m = (x / m - q₃) * m + x % m := by
    rw [Nat.sub_mul]
    omega
  have htwo : (x / m - q₃) * m ≤ 2 * m := Nat.mul_le_mul_right _ (by omega)
  have hthree : x - q₃ * m < 3 * m := by omega
  have hC : 3 * m < b ^ (k + 1) := by
    calc 3 * m < 3 * b ^ k := by omega
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ (k + 1) := by ring
  refine ⟨hQ', hQ, hle, hsub, hthree, hC, ?_, x / m - q₃, by omega, by omega, by omega⟩
  have hlo : (0 : ℤ) ≤ (x : ℤ) - q₃ * m := Int.sub_nonneg_of_le (by exact_mod_cast hle)
  have hhi : (x : ℤ) - q₃ * m < b ^ (k + 1) := by
    have h := hthree.trans hC
    zify [hle] at h
    exact h
  rw [← Int.sub_emod]
  exact (Int.emod_eq_of_lt hlo hhi).symm

end Cslib.Algorithms.Lean.BarrettReduction
