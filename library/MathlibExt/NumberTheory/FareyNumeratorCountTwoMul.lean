/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FareyNumeratorFormula
import Mathlib.Data.Finset.NatDivisors
import MathlibExt.NumberTheory.FareyNumeratorPeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Farey fractions with numerator twice a given number

For natural numbers `h` and `n` with `0 < h` and `2 * h < n`, doubling an even numerator
removes one totient block from the denominator count. For odd `h`, the formula uses Euler's
totient, a correction at `h = 1`, and a Möbius sum weighted by the parities of `n / d` for
`d ∣ h`.

## References

* Rogelio Tomás García, [Farey Fractions with Equal Numerators and the Rank of Unit
  Fractions](https://math.colgate.edu/~integers/y63/y63.pdf), *INTEGERS* 24 (2024),
  Article A63, pp. 1–9, Corollary 3 (p. 5), using Theorem 1 (pp. 3–4) and
  Corollary 2 (p. 5).
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset ArithmeticFunction

-- Translating a denominator by h preserves coprimality and shifts the allowed interval.
private theorem count_two_mul_even (h n : ℕ) (hh : 0 < h) (hhn : 2 * h < n)
    (he : Even h) : (fareyNumeratorCount n (2 * h) : ℤ) =
      fareyNumeratorCount n h - Nat.totient h := by
  have hcoprime (b : ℕ) : (2 * h).Coprime b ↔ h.Coprime b := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨And.right, fun hb => ⟨hb.coprime_dvd_left (even_iff_two_dvd.mp he), hb⟩⟩
  have hshift : fareyNumeratorCount (n - h) h = fareyNumeratorCount n (2 * h) := by
    unfold fareyNumeratorCount
    apply card_bij (fun b _ => b + h)
    · intro b hb
      simp only [mem_filter, mem_Icc, hcoprime, Nat.coprime_add_self_right] at hb ⊢
      exact ⟨⟨by omega, by omega⟩, hb.2⟩
    · intro a _ b _ hab
      omega
    · intro b hb
      simp only [mem_filter, mem_Icc, hcoprime] at hb
      have hbh : b - h + h = b := by omega
      refine ⟨b - h, ?_, hbh⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, Nat.coprime_add_self_right.mp ?_⟩
      simpa only [hbh] using hb.2
  have hperiod := fareyNumeratorCount_add_mul h (n - h) 1 hh (by omega)
  rw [one_mul, Nat.sub_add_cancel (by omega : h ≤ n), hshift] at hperiod
  omega

-- The divisors of twice an odd number consist of its odd divisors and their doubles.
private theorem sum_divisors_two_mul_of_odd (h : ℕ) (ho : Odd h) (f : ℕ → ℚ) :
    ∑ d ∈ (2 * h).divisors, f d = ∑ d ∈ h.divisors, (f d + f (2 * d)) := by
  rw [ho.coprime_two_left.divisors_mul, sum_map]
  change (∑ p ∈ (Nat.divisors 2 ×ˢ h.divisors).attach, f (p.val.1 * p.val.2)) = _
  rw [sum_attach _ (fun p : ℕ × ℕ => f (p.1 * p.2)),
    sum_product' _ _ (fun a b => f (a * b))]
  simp only [show (2 : ℕ).divisors = {1, 2} by decide,
    sum_pair (by decide : (1 : ℕ) ≠ 2), one_mul, sum_add_distrib]

private theorem twice_remainder_div_sub (n d : ℕ) (hd : 0 < d) :
    2 * ((n % (2 * d) : ℚ) / ((2 * d : ℕ) : ℚ)) - (n % d : ℚ) / d =
      (((n / d) % 2 : ℕ) : ℚ) := by
  have hmod : n % (2 * d) = n % d + d * ((n / d) % 2) := by
    simpa only [mul_comm 2 d] using (Nat.mod_mul (a := d) (b := 2) (x := n))
  rw [hmod]
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

private theorem twice_moebius_remainder_sum (h n : ℕ) (ho : Odd h) :
    2 * (∑ d ∈ (2 * h).divisors, (moebius d : ℚ) * ((n % d : ℚ) / d)) =
      (∑ d ∈ h.divisors, (moebius d : ℚ) * ((n % d : ℚ) / d)) -
        ∑ d ∈ h.divisors, (moebius d : ℚ) * (((n / d) % 2 : ℕ) : ℚ) := by
  rw [sum_divisors_two_mul_of_odd h ho, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hcop := ho.coprime_two_left.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  have hmoebius : moebius (2 * d) = -moebius d := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime Nat.prime_two,
      neg_one_mul]
  rw [hmoebius, Int.cast_neg]
  linear_combination -(moebius d : ℚ) * twice_remainder_div_sub n d (Nat.pos_of_mem_divisors hd)

/-- **Corollary 3**: for `0 < h < n/2`,
`N_n(2h) = N_n(h) - φ(h)` if `h` is even, and
`N_n(2h) = (N_n(h) - φ(h) - δ_{1h}
  + ∑_{d ∣ h} μ(d) w(n/d)) / 2` if `h` is odd, where
`w(x) = ⌊x⌋ mod 2` (written `(n / d) % 2`; the halved
case is stated for `2 * N_n(2h)`).

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 3. -/
public theorem fareyNumeratorCount_two_mul (h n : ℕ)
    (hh : 0 < h) (hhn : 2 * h < n) :
    (Even h → (fareyNumeratorCount n (2 * h) : ℤ) =
        fareyNumeratorCount n h - Nat.totient h) ∧
      (Odd h → 2 * (fareyNumeratorCount n (2 * h) : ℤ) =
        fareyNumeratorCount n h - Nat.totient h -
          (if h = 1 then 1 else 0) +
          ∑ d ∈ h.divisors,
            ArithmeticFunction.moebius d * (((n / d) % 2 : ℕ) : ℤ)) := by
  refine ⟨count_two_mul_even h n hh hhn, fun ho => ?_⟩
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_two,
    Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hlinear : 2 * ((h.totient : ℚ) * n / ((2 * h : ℕ) : ℚ)) =
      (h.totient : ℚ) * n / h := by
    push_cast
    field_simp
  rw [fareyNumeratorCount_formula h n hh (by omega),
    fareyNumeratorCount_formula (2 * h) n (by omega) hhn, Nat.totient_two_mul_of_odd ho,
    ite_eq_right (show 2 * h ≠ 1 by omega), add_zero]
  linear_combination hlinear - twice_moebius_remainder_sum h n ho

end MathlibExt.NumberTheory.FareyNumeratorWanted
