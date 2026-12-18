/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq

/-!
# Binary Sierpiński and Riesel repstrings of 659 and Sierpiński repdigits of 41

Repeating the binary digits of 659 with two zeros between successive copies gives a Sierpiński
number when the positive number of copies is congruent to 131 or 1361 modulo 2730, and a Riesel
number when it is congruent to 1369 or 2599 modulo 2730. Each residue class has a covering of
the exponent classes modulo 24 by six small primes. A repdigit with digit 41 is also a
Sierpiński number when its base is 87 modulo 11184810 and its length is 59 modulo 120.
For these repdigits, blocks of 120 added digits contribute zero modulo 11184810.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes, Leif Schaumann
  and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026),
  Article A12, Section 2 (pp. 3–4), Theorems 3.9 (pp. 6–7), 4.3 (pp. 9–10),
  4.4 and 4.6 (p. 10), and Table 1 (p. 11).
  https://math.colgate.edu/~integers/aa12/aa12.pdf
* The finite residue check follows `isSierpinskiNumber_repstring_18107` in
  `MathlibExt.NumberTheory.SierpinskiRepinteger18107`.
-/

namespace MetaMathlibExt

private theorem repstring_659_mul (t : ℕ) :
    repstring 2 659 2 t * 4095 = 659 * (4096 ^ t - 1) := by
  rw [repstring_eq_mul_geomSum (by decide), mul_assoc]
  exact congrArg (659 * ·) (geom_sum_mul_of_one_le (x := (4096 : ℕ)) (by decide) t)

/-- If `t ≡ s [MOD m]` and `s < m`, then `t = s + m * (t / m)`. -/
private theorem eq_add_mul_div_of_modEq {t s m : ℕ} (ht : t ≡ s [MOD m]) (hs : s < m) :
    t = s + m * (t / m) := by
  rw [← Nat.mod_eq_of_lt hs, ← (ht : t % m = s % m), Nat.mod_add_div]

-- The modulus includes the denominator. Since it is even, the cycle starts at power one.
private theorem pow_modEq_of_repstring_length {t s : ℕ} (hs : 0 < s) (hslt : s < 2730)
    (ht : t ≡ s [MOD 2730]) : 4096 ^ t ≡ 4096 ^ s [MOD 11184810 * 4095] := by
  have hperiod : 4096 ^ 2730 * 4096 ≡ 4096 [MOD 11184810 * 4095] := by decide +kernel
  have hcycle (q : ℕ) : (4096 ^ 2730) ^ q * 4096 ≡ 4096 [MOD 11184810 * 4095] := by
    induction q with
    | zero => rw [pow_zero, one_mul]
    | succ q ih =>
      rw [pow_succ', mul_assoc]
      exact (ih.mul_left _).trans hperiod
  have ht' : t = s - 1 + (2730 * (t / 2730) + 1) := by
    have hdiv := eq_add_mul_div_of_modEq ht hslt
    omega
  calc
    4096 ^ t = 4096 ^ (s - 1) * ((4096 ^ 2730) ^ (t / 2730) * 4096) := by
      conv_lhs => rw [ht', pow_add _ (s - 1), pow_succ, pow_mul]
    _ ≡ 4096 ^ (s - 1) * 4096 [MOD 11184810 * 4095] := (hcycle _).mul_left _
    _ = 4096 ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs]

private theorem repstring_659_modEq {t s a : ℕ} (hs : 0 < s) (hslt : s < 2730)
    (ht : t ≡ s [MOD 2730])
    (ha : 659 * (4096 ^ s - 1) ≡ a * 4095 [MOD 11184810 * 4095]) :
    repstring 2 659 2 t ≡ a [MOD 11184810] := by
  apply Nat.ModEq.mul_right_cancel' (c := 4095) (by decide)
  rw [repstring_659_mul]
  have hpow := pow_modEq_of_repstring_length hs hslt ht
  exact ((hpow.sub_right (Nat.one_le_pow _ _ (by decide))
    (Nat.one_le_pow _ _ (by decide))).mul_left 659).trans ha

private theorem cover_prime_data : ∀ p ∈ [3, 5, 7, 13, 17, 241],
    p.Prime ∧ p ≤ 241 ∧ p ∣ 11184810 ∧ 2 ^ 24 ≡ 1 [MOD p] := by decide +kernel

private theorem two_pow_modEq {p : ℕ} (hperiod : 2 ^ 24 ≡ 1 [MOD p]) (n : ℕ) :
    2 ^ n ≡ 2 ^ (n % 24) [MOD p] := calc
  2 ^ n = 2 ^ (n % 24) * (2 ^ 24) ^ (n / 24) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  _ ≡ 2 ^ (n % 24) [MOD p] := by
    simpa only [one_pow, mul_one] using (hperiod.pow (n / 24)).mul_left (2 ^ (n % 24))

/-- If `241 < a < 11184810`, `a` is odd and `k ≡ a [MOD 11184810]`, then `k` is odd, and for
every `n` each cover prime `p ∈ [3, 5, 7, 13, 17, 241]` is a prime with `p < k` and
`k * 2 ^ n ≡ a * 2 ^ (n % 24) [MOD p]`. -/
private theorem odd_and_cover_modEq {k a : ℕ} (ha : 241 < a) (ham : a < 11184810) (hao : Odd a)
    (hk : k ≡ a [MOD 11184810]) : Odd k ∧ ∀ n, ∀ p ∈ [3, 5, 7, 13, 17, 241],
      p.Prime ∧ p < k ∧ k * 2 ^ n ≡ a * 2 ^ (n % 24) [MOD p] := by
  have hdiv := eq_add_mul_div_of_modEq hk ham
  refine ⟨Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hao; omega), fun n p hp => ?_⟩
  obtain ⟨hprime, hpmax, hpm, hperiod⟩ := cover_prime_data p hp
  exact ⟨hprime, by omega, (hk.of_dvd hpm).mul (two_pow_modEq hperiod n)⟩

private theorem isSierpinskiNumber_of_cover {k a : ℕ} (ha : 241 < a) (ham : a < 11184810)
    (hao : Odd a) (hk : k ≡ a [MOD 11184810])
    (hcover : ∀ r : Fin 24, ∃ p ∈ [3, 5, 7, 13, 17, 241], a * 2 ^ (r : ℕ) + 1 ≡ 0 [MOD p]) :
    IsSierpinskiNumber k := by
  obtain ⟨hodd, hcongr⟩ := odd_and_cover_modEq ha ham hao hk
  refine isSierpinskiNumber_of_proper_divisors hodd (fun n _ => ?_)
  obtain ⟨p, hp, hzero⟩ := hcover ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hprime, hpk, hmod⟩ := hcongr n p hp
  have hdvd := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right 1).trans hzero)
  exact ⟨p, hprime.two_le,
    by have := Nat.le_mul_of_pos_right k (by positivity : 0 < 2 ^ n); omega, hdvd⟩

private theorem isRieselNumber_of_cover {k a : ℕ} (ha : 242 ≤ a) (ham : a < 11184810)
    (hao : Odd a) (hk : k ≡ a [MOD 11184810])
    (hcover : ∀ r : Fin 24, ∃ p ∈ [3, 5, 7, 13, 17, 241], a * 2 ^ (r : ℕ) ≡ 1 [MOD p]) :
    IsRieselNumber k := by
  obtain ⟨hodd, hcongr⟩ := odd_and_cover_modEq ha ham hao hk
  refine isRieselNumber_of_proper_divisors hodd (fun n hn => ?_)
  obtain ⟨p, hp, hone⟩ := hcover ⟨n % 24, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hprime, hpk, hmod⟩ := hcongr n p hp
  have hlarge : 2 * k ≤ k * 2 ^ n := by
    rw [Nat.mul_comm 2 k]
    exact Nat.mul_le_mul_left k (Nat.le_self_pow (by omega : n ≠ 0) 2)
  exact ⟨p, hprime.two_le, by omega, (hmod.trans hone).symm.dvd'⟩

/-- **Binary repstrings of 659 that are Sierpiński numbers.** For every natural number $t$ with
$t \equiv 131 \pmod{2730}$ or $t \equiv 1361 \pmod{2730}$, the binary repstring
$659_2^{(2;t)} = 659\,(2^{12t} - 1)/(2^{12} - 1)$ is a Sierpiński number. Its binary expansion is
that of $659$ (ten binary digits) written $t$ times with two zeros between consecutive copies.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.3
(`integers-2026-A12-thm-4-3`). -/
public theorem isSierpinskiNumber_repstring_659 {t : ℕ}
    (ht : t ≡ 131 [MOD 2730] ∨ t ≡ 1361 [MOD 2730]) : IsSierpinskiNumber (repstring 2 659 2 t) := by
  rcases ht with ht | ht
  · have hk := repstring_659_modEq (a := 2131099) (by decide) (by decide) ht (by decide +kernel)
    exact isSierpinskiNumber_of_cover (by decide) (by decide) (by decide) hk (by decide +kernel)
  · have hk := repstring_659_modEq (a := 1639459) (by decide) (by decide) ht (by decide +kernel)
    exact isSierpinskiNumber_of_cover (by decide) (by decide) (by decide) hk (by decide +kernel)

private theorem repstring_41_modEq {b t : ℕ} (hb : b ≡ 87 [MOD 11184810])
    (ht : t ≡ 59 [MOD 120]) : repstring b 41 0 t ≡ 10675607 [MOD 11184810] := by
  have hbdiv := eq_add_mul_div_of_modEq hb (by decide)
  have hdigits := Nat.digits_of_lt b 41 (by decide) (by omega)
  have hplace : b ^ (0 + (Nat.digits b 41).length) = b := by simp [hdigits]
  rw [repstring_eq_mul_geomSum (by rw [hplace]; omega), hplace]
  have hbase : (∑ i ∈ Finset.range t, b ^ i) ≡ ∑ i ∈ Finset.range t, 87 ^ i [MOD 11184810] :=
    Nat.ModEq.sum fun i _ => hb.pow i
  have htlen : t = 59 + 120 * (t / 120) := eq_add_mul_div_of_modEq ht (by decide)
  -- Multiply the block by 87^59 before reducing; 87 is not a unit modulo the full modulus.
  have hblock : 87 ^ 59 * (∑ i ∈ Finset.range 120, 87 ^ i) ≡ 0 [MOD 11184810] := by
    decide +kernel
  have hrepeat (q : ℕ) :
      (∑ i ∈ Finset.range (59 + 120 * q), 87 ^ i) ≡
        ∑ i ∈ Finset.range 59, 87 ^ i [MOD 11184810] := by
    induction q with
    | zero => exact Nat.ModEq.refl _
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Finset.sum_range_add]
      have htail : (∑ i ∈ Finset.range 120, 87 ^ (59 + 120 * q + i)) ≡ 0 [MOD 11184810] :=
        calc
          _ = 87 ^ (59 + 120 * q) * ∑ i ∈ Finset.range 120, 87 ^ i := by
            simp only [Finset.mul_sum, pow_add]
          _ = 87 ^ (120 * q) * (87 ^ 59 * ∑ i ∈ Finset.range 120, 87 ^ i) := by
            rw [pow_add, mul_assoc, mul_left_comm (87 ^ 59)]
          _ ≡ 0 [MOD 11184810] := by simpa only [mul_zero] using hblock.mul_left (87 ^ (120 * q))
      simpa only [add_zero] using ih.add htail
  refine (hbase.mul_left 41).trans ?_
  rw [htlen]
  exact ((hrepeat _).mul_left 41).trans (by decide +kernel)

/-- **Repdigits with digit 41 that are Sierpiński numbers.** Let $b$ and $t$ be natural numbers
with $b \equiv 87 \pmod{11184810}$ and $t \equiv 59 \pmod{120}$. Then the base-$b$ repdigit
$41_b^{(t)} = 41\,(b^t - 1)/(b - 1)$ is a Sierpiński number. Since $b \ge 87 > 41$, its $t$
base-$b$ digits all equal $41$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.9
(`integers-2026-A12-thm-3-9`). -/
public theorem isSierpinskiNumber_repstring_41 {b t : ℕ} (hb : b ≡ 87 [MOD 11184810])
    (ht : t ≡ 59 [MOD 120]) : IsSierpinskiNumber (repstring b 41 0 t) :=
  isSierpinskiNumber_of_cover (by decide) (by decide) (by decide) (repstring_41_modEq hb ht)
    (by decide +kernel)

/-- **Binary repstrings of 659 that are Riesel numbers.** For every natural number $t$ with
$t \equiv 1369 \pmod{2730}$ or $t \equiv 2599 \pmod{2730}$, the binary repstring
$659_2^{(2;t)} = 659\,(2^{12t} - 1)/(2^{12} - 1)$ is a Riesel number. Its binary expansion is that
of $659$ (ten binary digits) written $t$ times with two zeros between consecutive copies.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.4
(`integers-2026-A12-thm-4-4`). -/
public theorem isRieselNumber_repstring_659 {t : ℕ}
    (ht : t ≡ 1369 [MOD 2730] ∨ t ≡ 2599 [MOD 2730]) : IsRieselNumber (repstring 2 659 2 t) := by
  rcases ht with ht | ht
  · have hk := repstring_659_modEq (a := 1254341) (by decide) (by decide) ht (by decide +kernel)
    exact isRieselNumber_of_cover (by decide) (by decide) (by decide) hk (by decide +kernel)
  · have hk := repstring_659_modEq (a := 762701) (by decide) (by decide) ht (by decide +kernel)
    exact isRieselNumber_of_cover (by decide) (by decide) (by decide) hk (by decide +kernel)

end MetaMathlibExt
