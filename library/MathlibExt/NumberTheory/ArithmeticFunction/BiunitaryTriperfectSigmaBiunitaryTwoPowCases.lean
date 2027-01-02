/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisor
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.PrimitiveDivisor
import MathlibExt.NumberTheory.UnitaryDivisor
import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowAddOne
import MathlibExt.NumberTheory.PrimitivePrimeDivisorPowSubOne

/-!
# Prime factors of the biunitary divisor sum of a power of `2`

This module proves `MetaMathlibExt.sigmaBiunitary_two_pow_cases`: for `e ≥ 6` with
`e ≠ 8, 12`, writing `e = 2s - 1 - δ` with `δ ∈ {0, 1}`, either (a) `δ = 0` and
`σ**(2^e)` has two distinct prime factors in `(5, 2^s - 1]`, or (b) `5 ∣ σ**(2^e)`,
or (c) `σ**(2^e)` has two distinct prime factors each equal to `2^(s-1) - 1` or
`2^s + 1` or at most `√(2^s - 3)` (and above `5`), with `4 ∣ s` and `δ = 1` whenever
some factor equals `2^(s-1) - 1` or `2^s + 1`.

The proof factors `σ**(2^e) = (2^s + 1) * (2^(s-δ) - 1)`, shows `5` divides the sum
unless `s` avoids two residue classes modulo `4`, and otherwise produces two
distinct prime factors: from Bang–Zsigmondy primitive prime divisors of `2^s - 1`
and `2^(2s) - 1` (for odd `s` with `δ = 0`), from a Bang–Zsigmondy primitive prime
divisor of `2^t - 1` and the primitive prime divisor of `2^t + 1` from
`exists_primitivePrimeDivisor_pow_add_one`, where `s = 2t + 1` with `t` odd (that is,
`s ≡ 3 (mod 4)` and `δ = 1`), using `2^(s-1) - 1 = (2^t - 1)(2^t + 1)`, or from
least prime factors (for `4 ∣ s`).

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 7 (`jis-2025-25.4.5-lem-7`).

Lemma 2.7 (III) of that paper (two distinct prime factors `≥ 127` of `σ**(3^f)` for `f ≥ 18` or
`f ∈ {13, 14}`) is false as printed for `f = 19, 20, 23, 24`, e.g.
`σ**(3^19) = 1743392200 = 2³ · 5² · 11² · 61 · 1181`. The paper's proofs of Theorem 1.1 and
Lemma 3.7 invoke it.
-/

namespace MetaMathlibExt

-- Closed form `σ**(2^e) = (2^s + 1) * (2^(s-δ) - 1)` for `e + 1 + δ = 2s`.
private theorem sigmaBiunitary_two_pow_eq (e s δ : ℕ) (he : 0 < e) (hδ : δ ≤ 1)
    (hes : e + 1 + δ = 2 * s) :
    sigmaBiunitary (2 ^ e) = (2 ^ s + 1) * (2 ^ (s - δ) - 1) := by
  have h1 : e / 2 + 1 = s := by omega
  have h2 : (e + 1) / 2 = s - δ := by omega
  rw [sigmaBiunitary_prime_pow_eq_mul_sum Nat.prime_two e he, h1, h2,
    Nat.geomSum_eq (le_refl 2),
    show (2 : ℕ) - 1 = 1 by decide, Nat.div_one]

private theorem five_dvd_two_pow_four_mul_sub_one (j : ℕ) :
    5 ∣ 2 ^ (4 * j) - 1 := by
  have h16 : (2 : ℕ) ^ (4 * j) = 16 ^ j := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
  have h := Nat.sub_dvd_pow_sub_pow 16 1 j
  rw [show (16 : ℕ) - 1 = 15 by decide, one_pow] at h
  rw [h16]
  exact dvd_trans (by decide : (5 : ℕ) ∣ 15) h

private theorem five_dvd_two_pow_four_mul_add_two_add_one (j : ℕ) :
    5 ∣ 2 ^ (4 * j + 2) + 1 := by
  have hexp : (2 : ℕ) ^ (4 * j + 2) = 4 ^ (2 * j + 1) := by
    rw [show 4 * j + 2 = 2 * (2 * j + 1) by ring, pow_mul,
      show (2 : ℕ) ^ 2 = 4 by decide]
  rw [hexp]
  have h := Odd.nat_add_dvd_pow_add_pow 4 1 (⟨j, rfl⟩ : Odd (2 * j + 1))
  rwa [show (4 : ℕ) + 1 = 5 by decide, one_pow] at h

private theorem pow2_mod3_even (k : ℕ) : (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : (2 : ℕ) ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      ring
    rw [h4]
    omega

private theorem pow2_mod5_add3 (u : ℕ) : (2 ^ (4 * u + 3)) % 5 = 3 := by
  induction u with
  | zero => decide
  | succ u ih =>
    have h16 : (2 : ℕ) ^ (4 * (u + 1) + 3) = 16 * 2 ^ (4 * u + 3) := by
      rw [show 4 * (u + 1) + 3 = (4 * u + 3) + 4 by ring, pow_add]
      ring
    rw [h16]
    omega

/-- **Prime factors of the biunitary divisor sum of a power of $2$.** Let $e$, $s$ and $\delta$
be natural numbers with $\delta \in \{0, 1\}$ and $e = 2s - 1 - \delta$, suppose $e \ge 6$ and
$e \notin \{8, 12\}$, and write $\sigma^{**}$ for the biunitary divisor sum. Then at least one of
the following holds:
(a) $\delta = 0$ and $\sigma^{**}(2^e)$ has two distinct prime factors $q_1, q_2$ with
$5 < q_i \le 2^s - 1$ for $i = 1, 2$;
(b) $5 \mid \sigma^{**}(2^e)$;
(c) $\sigma^{**}(2^e)$ has two distinct prime factors $q_1, q_2$ such that each $q_i$ equals
$2^{s-1} - 1$ or $2^s + 1$ or satisfies $5 < q_i$ and $q_i^2 \le 2^s - 3$, and if some $q_i$
equals $2^{s-1} - 1$ or $2^s + 1$, then $4 \mid s$ and $\delta = 1$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 7 (`jis-2025-25.4.5-lem-7`). -/
public theorem sigmaBiunitary_two_pow_cases (e s δ : ℕ) (hδ : δ ≤ 1)
    (hes : e + 1 + δ = 2 * s) (he : 6 ≤ e) (he8 : e ≠ 8) (he12 : e ≠ 12) :
    (δ = 0 ∧ ∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ sigmaBiunitary (2 ^ e) ∧
        q₂ ∣ sigmaBiunitary (2 ^ e) ∧ 5 < q₁ ∧ q₁ ≤ 2 ^ s - 1 ∧ 5 < q₂ ∧ q₂ ≤ 2 ^ s - 1) ∨
      5 ∣ sigmaBiunitary (2 ^ e) ∨
      (∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ∣ sigmaBiunitary (2 ^ e) ∧
        q₂ ∣ sigmaBiunitary (2 ^ e) ∧
        ∀ q ∈ ({q₁, q₂} : Finset ℕ),
          (q = 2 ^ (s - 1) - 1 ∨ q = 2 ^ s + 1 ∨ (5 < q ∧ q ^ 2 ≤ 2 ^ s - 3)) ∧
            ((q = 2 ^ (s - 1) - 1 ∨ q = 2 ^ s + 1) → 4 ∣ s ∧ δ = 1)) := by
  have hs4 : 4 ≤ s := by omega
  have he0 : 0 < e := by omega
  rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl
  · -- When `δ = 0`, the sum is `(2^s + 1) * (2^s - 1)`.
    have hσ := sigmaBiunitary_two_pow_eq e s 0 he0 hδ hes
    rw [Nat.sub_zero] at hσ
    rw [hσ]
    by_cases hpar : Even s
    · -- Even `s`: `5` divides one of the two factors.
      right; left
      obtain ⟨k, hk⟩ := hpar
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hs4j : s = 4 * j := by omega
        have h5 : 5 ∣ 2 ^ s - 1 := by
          have h := five_dvd_two_pow_four_mul_sub_one j
          rwa [← hs4j] at h
        exact dvd_mul_of_dvd_right h5 _
      · have hs4j : s = 4 * j + 2 := by omega
        have h5 : 5 ∣ 2 ^ s + 1 := by
          have h := five_dvd_two_pow_four_mul_add_two_add_one j
          rwa [← hs4j] at h
        exact dvd_mul_of_dvd_left h5 _
    · -- Odd `s`: two primitive prime divisors give (a).
      have hsodd : Odd s := Nat.not_even_iff_odd.mp hpar
      have hs5 : 5 ≤ s := by
        obtain ⟨t, ht⟩ := hsodd
        omega
      have h2s8 : 8 ≤ (2 : ℕ) ^ s := by
        have h := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 3 ≤ s by omega)
        norm_num at h
        exact h
      have hpos : 1 ≤ (2 : ℕ) ^ s := Nat.one_le_pow _ _ (by decide)
      have hexc1 : ¬ IsBangZsigmondyExceptional 2 1 s := by
        rintro (⟨_, _, h6⟩ | ⟨h2, _⟩)
        · obtain ⟨t, ht⟩ := hsodd
          omega
        · omega
      obtain ⟨q₁, hq₁⟩ := bangZsigmondy_exists_primitivePrimeDivisor
        (by decide : 0 < 1) (by decide : 1 < 2)
        (Nat.coprime_one_right 2) (by omega : 2 ≤ s) hexc1
      have hq₁' : IntegerSequence.IsPrimitivePrimeDivisor
        (fun m => (2 : ℤ) ^ m - 1) s q₁ := by
        simpa only [Nat.cast_ofNat, Nat.cast_one, one_pow] using hq₁
      have hmod₁ := primitivePrimeDivisor_pow_sub_one_mod_eq_one 2 s q₁
        (by omega) hq₁'
      have hle₁ : s + 1 ≤ q₁ := by
        rcases lt_or_ge q₁ (s + 1) with hlt | hge
        · rcases lt_or_ge q₁ s with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hmod₁
            have h2le := hq₁.prime.two_le
            omega
          · have heq : q₁ = s := by omega
            rw [heq, Nat.mod_self] at hmod₁
            exact (one_ne_zero hmod₁.symm).elim
        · exact hge
      have hq₁ne6 : q₁ ≠ 6 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 6) hq₁.prime
      have hq₁gt : 5 < q₁ := by omega
      have hdvd₁ : q₁ ∣ 2 ^ s - 1 := by
        have hcast : ((q₁ : ℕ) : ℤ) ∣ (((2 ^ s - 1 : ℕ)) : ℤ) := by
          rw [Int.ofNat_sub hpos, Int.natCast_pow, Int.ofNat_one]
          exact hq₁'.dvd
        exact_mod_cast hcast
      have hq₁le : q₁ ≤ 2 ^ s - 1 := Nat.le_of_dvd (by omega) hdvd₁
      have hexc2 : ¬ IsBangZsigmondyExceptional 2 1 (2 * s) := by
        rintro (⟨_, _, h6⟩ | ⟨h2, _⟩) <;> omega
      obtain ⟨q₂, hq₂⟩ := bangZsigmondy_exists_primitivePrimeDivisor
        (by decide : 0 < 1) (by decide : 1 < 2)
        (Nat.coprime_one_right 2) (by omega : 2 ≤ 2 * s) hexc2
      have hq₂' : IntegerSequence.IsPrimitivePrimeDivisor
        (fun m => (2 : ℤ) ^ m - 1) (2 * s) q₂ := by
        simpa only [Nat.cast_ofNat, Nat.cast_one, one_pow] using hq₂
      have hmod₂ := primitivePrimeDivisor_pow_sub_one_mod_eq_one 2 (2 * s) q₂
        (by omega) hq₂'
      have hle₂ : 2 * s + 1 ≤ q₂ := by
        rcases lt_or_ge q₂ (2 * s + 1) with hlt | hge
        · rcases lt_or_ge q₂ (2 * s) with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hmod₂
            have h2le := hq₂.prime.two_le
            omega
          · have heq : q₂ = 2 * s := by omega
            rw [heq, Nat.mod_self] at hmod₂
            exact (one_ne_zero hmod₂.symm).elim
        · exact hge
      have hq₂gt : 5 < q₂ := by omega
      have hpos2 : 1 ≤ (2 : ℕ) ^ (2 * s) := Nat.one_le_pow _ _ (by decide)
      have hdvd2s : q₂ ∣ 2 ^ (2 * s) - 1 := by
        have hcast : ((q₂ : ℕ) : ℤ) ∣ (((2 ^ (2 * s) - 1 : ℕ)) : ℤ) := by
          rw [Int.ofNat_sub hpos2, Int.natCast_pow, Int.ofNat_one]
          exact hq₂'.dvd
        exact_mod_cast hcast
      have h2s : (2 : ℕ) ^ (2 * s) = (2 ^ s) * (2 ^ s) := by
        rw [show 2 * s = s + s by ring, pow_add]
      rw [h2s, mul_self_tsub_one] at hdvd2s
      have hnot1 : ¬ q₂ ∣ 2 ^ s - 1 := by
        intro hcon
        apply hq₂'.not_dvd_of_lt (by omega : 1 ≤ s) (by omega : s < 2 * s)
        have hcast : ((q₂ : ℕ) : ℤ) ∣ (((2 ^ s - 1 : ℕ)) : ℤ) := by
          exact_mod_cast hcon
        rwa [Int.ofNat_sub hpos, Int.natCast_pow, Int.ofNat_one] at hcast
      have hdvd₂ : q₂ ∣ 2 ^ s + 1 := (hq₂.prime.dvd_mul.mp hdvd2s).resolve_right hnot1
      have h3dvd : 3 ∣ 2 ^ s + 1 := by
        have h := Odd.nat_add_dvd_pow_add_pow 2 1 hsodd
        rw [show (2 : ℕ) + 1 = 3 by decide, one_pow] at h
        exact h
      have hq₂ne3 : q₂ ≠ 3 := by omega
      have hcop : q₂.Coprime 3 :=
        (Nat.coprime_primes hq₂.prime Nat.prime_three).mpr hq₂ne3
      have hMpos : 0 < (2 ^ s + 1) / 3 := by omega
      have h3eq : (2 : ℕ) ^ s + 1 = 3 * ((2 ^ s + 1) / 3) :=
        (Nat.mul_div_cancel' h3dvd).symm
      have hdvdM : q₂ ∣ (2 ^ s + 1) / 3 := by
        have h := hdvd₂
        rw [h3eq] at h
        exact hcop.dvd_of_dvd_mul_left h
      have hle₂M : q₂ ≤ (2 ^ s + 1) / 3 := Nat.le_of_dvd hMpos hdvdM
      have hMle : (2 ^ s + 1) / 3 ≤ 2 ^ s - 1 := by omega
      have hq₂le : q₂ ≤ 2 ^ s - 1 := le_trans hle₂M hMle
      have hne : q₁ ≠ q₂ := by
        intro hcon
        rw [hcon] at hdvd₁
        exact hnot1 hdvd₁
      left
      exact ⟨rfl, q₁, q₂, hne, hq₁.prime, hq₂.prime,
        dvd_mul_of_dvd_right hdvd₁ _, dvd_mul_of_dvd_left hdvd₂ _,
        hq₁gt, hq₁le, hq₂gt, hq₂le⟩
  · -- When `δ = 1`, the sum is `(2^s + 1) * (2^(s-1) - 1)`.
    have hσ := sigmaBiunitary_two_pow_eq e s 1 he0 hδ hes
    rw [hσ]
    by_cases h5 : 5 ∣ (2 ^ s + 1) * (2 ^ (s - 1) - 1)
    · exact Or.inr (Or.inl h5)
    · by_cases hpar : Even s
      · -- Even `s`: then `4 ∣ s`, and least prime factors give (c).
        obtain ⟨k, hk⟩ := hpar
        rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hs4j : s = 4 * j := by omega
          have h4s : 4 ∣ s := ⟨j, by omega⟩
          have hs1odd : Odd (s - 1) := ⟨k - 1, by omega⟩
          have h2s1ge : 8 ≤ (2 : ℕ) ^ (s - 1) := by
            have h :=
              pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 3 ≤ s - 1 by omega)
            norm_num at h
            exact h
          have h2sge : 2 ≤ (2 : ℕ) ^ s := by
            have h :=
              pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ s by omega)
            simpa using h
          have h2s_eq : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega]
            rw [pow_succ']
          have hX1 : 1 ≤ (2 : ℕ) ^ (s - 1) := Nat.one_le_pow _ _ (by decide)
          have h3a : ¬ 3 ∣ 2 ^ (s - 1) - 1 := by
            intro hcon
            have h3b : 3 ∣ 2 ^ (s - 1) + 1 := by
              have h := Odd.nat_add_dvd_pow_add_pow 2 1 hs1odd
              rw [show (2 : ℕ) + 1 = 3 by decide, one_pow] at h
              exact h
            have h32 : (3 : ℕ) ∣ 2 := by
              have h := Nat.dvd_sub h3b hcon
              rwa [show (2 ^ (s - 1) + 1) - (2 ^ (s - 1) - 1) = 2 by omega] at h
            exact absurd h32 (by decide)
          have h5a : ¬ 5 ∣ 2 ^ (s - 1) - 1 := by
            have hj1 : 1 ≤ j := by omega
            have hform : s - 1 = 4 * (j - 1) + 3 := by omega
            have hmod : ((2 : ℕ) ^ (s - 1)) % 5 = 3 := by
              rw [hform]
              exact pow2_mod5_add3 (j - 1)
            intro hcon
            obtain ⟨t, ht⟩ := hcon
            omega
          have h3b : ¬ 3 ∣ 2 ^ s + 1 := by
            have hform : s = 2 * k := by omega
            have hmod : ((2 : ℕ) ^ s) % 3 = 1 := by
              rw [hform]
              exact pow2_mod3_even k
            intro hcon
            obtain ⟨t, ht⟩ := hcon
            omega
          have h5b : ¬ 5 ∣ 2 ^ s + 1 := by
            have hmod : ((2 : ℕ) ^ s) % 5 = 1 := by
              rw [hs4j, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide, Nat.pow_mod,
                show (16 : ℕ) % 5 = 1 by decide, one_pow,
                show (1 : ℕ) % 5 = 1 by decide]
            intro hcon
            obtain ⟨t, ht⟩ := hcon
            omega
          set m₁ := 2 ^ (s - 1) - 1 with hm₁
          have hm₁ge : 7 ≤ m₁ := by omega
          have hm₁ne1 : m₁ ≠ 1 := by omega
          have hq₁prime : m₁.minFac.Prime := Nat.minFac_prime hm₁ne1
          have hq₁dvd : m₁.minFac ∣ m₁ := Nat.minFac_dvd m₁
          have hq₁gt : 5 < m₁.minFac := by
            by_contra hle
            have hle' : m₁.minFac ≤ 5 := by omega
            have h2le := hq₁prime.two_le
            rcases (by omega : m₁.minFac = 2 ∨ m₁.minFac = 3 ∨
              m₁.minFac = 4 ∨ m₁.minFac = 5) with h | h | h | h
            · rw [h, hm₁] at hq₁dvd
              have hs2 : 2 ≤ s := by omega
              have hev : (2 : ℕ) ^ (s - 1) = 2 * 2 ^ (s - 2) := by
                rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
              omega
            · rw [h, hm₁] at hq₁dvd
              exact h3a hq₁dvd
            · rw [h] at hq₁prime
              exact (by decide : ¬ Nat.Prime 4) hq₁prime
            · rw [h, hm₁] at hq₁dvd
              exact h5a hq₁dvd
          set m₂ := 2 ^ s + 1 with hm₂
          have hm₂ne1 : m₂ ≠ 1 := by omega
          have hq₂prime : m₂.minFac.Prime := Nat.minFac_prime hm₂ne1
          have hq₂dvd : m₂.minFac ∣ m₂ := Nat.minFac_dvd m₂
          have hq₂gt : 5 < m₂.minFac := by
            by_contra hle
            have hle' : m₂.minFac ≤ 5 := by omega
            have h2le := hq₂prime.two_le
            rcases (by omega : m₂.minFac = 2 ∨ m₂.minFac = 3 ∨
              m₂.minFac = 4 ∨ m₂.minFac = 5) with h | h | h | h
            · rw [h, hm₂] at hq₂dvd
              have hev : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
                conv_lhs => rw [show s = (s - 1) + 1 by omega]
                rw [pow_succ']
              omega
            · rw [h, hm₂] at hq₂dvd
              exact h3b hq₂dvd
            · rw [h] at hq₂prime
              exact (by decide : ¬ Nat.Prime 4) hq₂prime
            · rw [h, hm₂] at hq₂dvd
              exact h5b hq₂dvd
          have hne : m₁.minFac ≠ m₂.minFac := by
            intro hcon
            have hd1 : m₂.minFac ∣ m₁ := by rwa [← hcon]
            rw [hm₁] at hd1
            have hd3 : m₂.minFac ∣ 2 ^ s - 2 := by
              have hmul := dvd_mul_of_dvd_left hd1 2
              have heq : (2 ^ (s - 1) - 1) * 2 = 2 ^ s - 2 := by omega
              rwa [heq] at hmul
            have hd2 : m₂.minFac ∣ 2 ^ s + 1 := by
              have h := hq₂dvd
              rwa [hm₂] at h
            have hd4 : m₂.minFac ∣ 3 := by
              have h := Nat.dvd_sub hd2 hd3
              rwa [show (2 ^ s + 1) - (2 ^ s - 2) = 3 by omega] at h
            have hq3 : m₂.minFac = 3 := by
              rcases (Nat.dvd_prime Nat.prime_three).mp hd4 with h1 | h3
              · exact absurd h1 hq₂prime.ne_one
              · exact h3
            omega
          have hclass₁ : m₁.minFac = m₁ ∨ m₁.minFac ^ 2 ≤ 2 ^ s - 3 := by
            by_cases hprime : m₁.Prime
            · exact Or.inl hprime.minFac_eq
            · right
              have hle := Nat.minFac_sq_le_self (by omega : 0 < m₁) hprime
              omega
          have hnsq : ¬ IsSquare (2 ^ s + 1) := by
            intro hsq
            obtain ⟨t, ht⟩ := hsq
            have hsq1 : (2 ^ k) * (2 ^ k) = 2 ^ s := by rw [← pow_add, ← hk]
            have hlow : (2 ^ k) * (2 ^ k) < 2 ^ s + 1 := by omega
            have hhigh : 2 ^ s + 1 < (2 ^ k + 1) * (2 ^ k + 1) := by
              have hexp : (2 ^ k + 1) * (2 ^ k + 1) =
                (2 ^ k) * (2 ^ k) + 2 * (2 ^ k) + 1 := by ring
              have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
              omega
            have ht1 : 2 ^ k < t := by
              by_contra hcon
              have hle : t ≤ 2 ^ k := by omega
              have h := Nat.mul_le_mul hle hle
              omega
            have ht2 : t < 2 ^ k + 1 := by
              by_contra hcon
              have hle : 2 ^ k + 1 ≤ t := by omega
              have h := Nat.mul_le_mul hle hle
              omega
            omega
          have hodd2 : Odd m₂.minFac := by
            rw [← Nat.not_even_iff_odd]
            intro hcon
            have h2dvd : 2 ∣ m₂.minFac := even_iff_two_dvd.mp hcon
            have h2m : 2 ∣ m₂ := dvd_trans h2dvd hq₂dvd
            rw [hm₂] at h2m
            have hev : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
              conv_lhs => rw [show s = (s - 1) + 1 by omega]
              rw [pow_succ']
            omega
          have hXmod4 : (m₂.minFac ^ 2) % 4 = 1 := by
            obtain ⟨u, hu⟩ := hodd2
            have hexp : m₂.minFac ^ 2 = 4 * (u * (u + 1)) + 1 := by
              rw [hu]; ring
            omega
          have hE1mod4 : (2 ^ s - 1) % 4 = 3 := by
            have hs2 : 2 ≤ s := by omega
            have h4 : (2 : ℕ) ^ s = 4 * 2 ^ (s - 2) := by
              conv_lhs => rw [show s = (s - 2) + 2 by omega]
              rw [pow_add]
              ring
            have hY1 : 1 ≤ 2 ^ (s - 2) := Nat.one_le_pow _ _ (by decide)
            omega
          have hXmod2 : (m₂.minFac ^ 2) % 2 = 1 := by omega
          have hEmod2 : ((2 : ℕ) ^ s) % 2 = 0 := by
            have hev : Even (2 ^ s) := ⟨2 ^ (s - 1), by omega⟩
            rwa [Nat.even_iff] at hev
          have hne_sq : m₂.minFac ^ 2 ≠ 2 ^ s + 1 := by
            intro hcon
            apply hnsq
            exact ⟨m₂.minFac, by rw [← hcon, pow_two]⟩
          have hclass₂ : m₂.minFac = m₂ ∨ m₂.minFac ^ 2 ≤ 2 ^ s - 3 := by
            by_cases hprime : m₂.Prime
            · exact Or.inl hprime.minFac_eq
            · right
              have hle := Nat.minFac_sq_le_self (by omega : 0 < m₂) hprime
              omega
          right; right
          refine ⟨m₁.minFac, m₂.minFac, hne, hq₁prime, hq₂prime, ?_, ?_, ?_⟩
          · exact dvd_mul_of_dvd_right hq₁dvd _
          · exact dvd_mul_of_dvd_left hq₂dvd _
          · intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · refine ⟨?_, ?_⟩
              · rcases hclass₁ with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨hq₁gt, h⟩)
              · intro _
                exact ⟨h4s, rfl⟩
            · refine ⟨?_, ?_⟩
              · rcases hclass₂ with h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨hq₂gt, h⟩)
              · intro _
                exact ⟨h4s, rfl⟩
        · -- `k` odd: `5 ∣ σ`, contradiction.
          exfalso; apply h5
          have hs4j : s = 4 * j + 2 := by omega
          have h5dvd : 5 ∣ 2 ^ s + 1 := by
            have h := five_dvd_two_pow_four_mul_add_two_add_one j
            rwa [← hs4j] at h
          exact dvd_mul_of_dvd_left h5dvd _
      · -- Odd `s`: then `s ≡ 3 mod 4`, and primitive prime divisors give (c).
        have hsodd : Odd s := Nat.not_even_iff_odd.mp hpar
        obtain ⟨t, ht⟩ := hsodd
        have hs5 : s ≠ 5 := by
          intro hcon
          apply he8
          omega
        have hs7 : s ≠ 7 := by
          intro hcon
          apply he12
          omega
        rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
        · -- `t` even: `s ≡ 1 mod 4`, so `5 ∣ σ`.
          exfalso; apply h5
          have hs1 : s - 1 = 4 * u := by omega
          have h5dvd : 5 ∣ 2 ^ (s - 1) - 1 := by
            have h := five_dvd_two_pow_four_mul_sub_one u
            rwa [hs1]
          exact dvd_mul_of_dvd_right h5dvd _
        · -- `t` odd: two primitive prime divisors below `2^t + 1`.
          have ht5 : 5 ≤ t := by omega
          have hX32 : 32 ≤ (2 : ℕ) ^ t := by
            have h :=
              pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 5 ≤ t by omega)
            norm_num at h
            exact h
          have h2t2 : 2 ≤ (2 : ℕ) ^ t := by
            have h :=
              pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t by omega)
            simpa using h
          have hmul := Nat.mul_le_mul hX32 (le_refl (2 ^ t))
          have h2s : (2 : ℕ) ^ s = 2 * ((2 ^ t) * (2 ^ t)) := by
            rw [show s = t + t + 1 by omega, pow_succ', pow_add]
          have h2s1 : (2 : ℕ) ^ (s - 1) = (2 ^ t) * (2 ^ t) := by
            rw [show s - 1 = t + t by omega, pow_add]
          have hexc1 : ¬ IsBangZsigmondyExceptional 2 1 t := by
            rintro (⟨_, _, h6⟩ | ⟨h2, _⟩) <;> omega
          obtain ⟨q₁, hq₁⟩ := bangZsigmondy_exists_primitivePrimeDivisor
            (by decide : 0 < 1) (by decide : 1 < 2)
            (Nat.coprime_one_right 2) (by omega : 2 ≤ t) hexc1
          have hq₁' : IntegerSequence.IsPrimitivePrimeDivisor
            (fun m => (2 : ℤ) ^ m - 1) t q₁ := by
            simpa only [Nat.cast_ofNat, Nat.cast_one, one_pow] using hq₁
          have hmod₁ := primitivePrimeDivisor_pow_sub_one_mod_eq_one 2 t q₁
            (by omega) hq₁'
          have hle₁ : t + 1 ≤ q₁ := by
            rcases lt_or_ge q₁ (t + 1) with hlt | hge
            · rcases lt_or_ge q₁ t with hlt2 | hge2
              · rw [Nat.mod_eq_of_lt hlt2] at hmod₁
                have h2le := hq₁.prime.two_le
                omega
              · have heq : q₁ = t := by omega
                rw [heq, Nat.mod_self] at hmod₁
                exact (one_ne_zero hmod₁.symm).elim
            · exact hge
          have hq₁ne6 : q₁ ≠ 6 := by
            rintro rfl
            exact (by decide : ¬ Nat.Prime 6) hq₁.prime
          have hq₁gt : 5 < q₁ := by omega
          have hpost : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_pow _ _ (by decide)
          have hdvd₁t : q₁ ∣ 2 ^ t - 1 := by
            have hcast : ((q₁ : ℕ) : ℤ) ∣ (((2 ^ t - 1 : ℕ)) : ℤ) := by
              rw [Int.ofNat_sub hpost, Int.natCast_pow, Int.ofNat_one]
              exact hq₁'.dvd
            exact_mod_cast hcast
          have hfactor : (2 : ℕ) ^ (s - 1) - 1 = (2 ^ t - 1) * (2 ^ t + 1) := by
            have h2t : (2 : ℕ) ^ (2 * t) = (2 ^ t) * (2 ^ t) := by
              rw [show 2 * t = t + t by ring, pow_add]
            rw [show s - 1 = 2 * t by omega, h2t, mul_self_tsub_one]
            ring
          have hdvd₁ : q₁ ∣ 2 ^ (s - 1) - 1 := by
            have h := dvd_mul_of_dvd_left hdvd₁t (2 ^ t + 1)
            rwa [← hfactor] at h
          have hub₁ : q₁ ≤ 2 ^ t + 1 := by
            have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ t - 1) hdvd₁t
            omega
          have hsq₁ : q₁ ^ 2 ≤ 2 ^ s - 3 := by
            have h1 : q₁ ^ 2 ≤ (2 ^ t + 1) ^ 2 :=
              pow_le_pow_left₀ (Nat.zero_le _) hub₁ 2
            have hexp : ((2 : ℕ) ^ t + 1) ^ 2
                = (2 ^ t) * (2 ^ t) + 2 * (2 ^ t) + 1 := by
              ring
            have h2 : ((2 : ℕ) ^ t + 1) ^ 2 ≤ 2 ^ s - 3 := by omega
            exact le_trans h1 h2
          have hexc2 : ¬ ((2 : ℕ) = 2 ∧ t = 3) := by
            rintro ⟨_, h3⟩
            omega
          have hexc2' : ¬ (t = 1 ∧ ∃ k : ℕ, 2 + 1 = 2 ^ k) := by
            rintro ⟨h1, _⟩
            omega
          obtain ⟨q₂, hq₂, hmod₂⟩ := exists_primitivePrimeDivisor_pow_add_one
            2 t (by decide) (by omega) hexc2 hexc2'
          have hle₂ : 2 * t + 1 ≤ q₂ := by
            rcases lt_or_ge q₂ (2 * t + 1) with hlt | hge
            · rcases lt_or_ge q₂ (2 * t) with hlt2 | hge2
              · rw [Nat.mod_eq_of_lt hlt2] at hmod₂
                have h2le := hq₂.prime.two_le
                omega
              · have heq : q₂ = 2 * t := by omega
                rw [heq, Nat.mod_self] at hmod₂
                exact (one_ne_zero hmod₂.symm).elim
            · exact hge
          have hq₂gt : 5 < q₂ := by omega
          have hdvd₂t : q₂ ∣ 2 ^ t + 1 := by exact_mod_cast hq₂.dvd
          have hdvd₂ : q₂ ∣ 2 ^ (s - 1) - 1 := by
            have h := dvd_mul_of_dvd_right hdvd₂t (2 ^ t - 1)
            rwa [← hfactor] at h
          have hub₂ : q₂ ≤ 2 ^ t + 1 :=
            Nat.le_of_dvd (by omega) hdvd₂t
          have hsq₂ : q₂ ^ 2 ≤ 2 ^ s - 3 := by
            have h1 : q₂ ^ 2 ≤ (2 ^ t + 1) ^ 2 :=
              pow_le_pow_left₀ (Nat.zero_le _) hub₂ 2
            have hexp : ((2 : ℕ) ^ t + 1) ^ 2
                = (2 ^ t) * (2 ^ t) + 2 * (2 ^ t) + 1 := by
              ring
            have h2 : ((2 : ℕ) ^ t + 1) ^ 2 ≤ 2 ^ s - 3 := by omega
            exact le_trans h1 h2
          have hne : q₁ ≠ q₂ := by
            intro hcon
            rw [hcon] at hdvd₁t
            have hd2 : q₂ ∣ 2 := by
              have h := Nat.dvd_sub hdvd₂t hdvd₁t
              rwa [show (2 ^ t + 1) - (2 ^ t - 1) = 2 by omega] at h
            have hq2 : q₂ = 2 := by
              rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
              · exact absurd h1 hq₂.prime.ne_one
              · exact h2
            omega
          right; right
          refine ⟨q₁, q₂, hne, hq₁.prime, hq₂.prime, ?_, ?_, ?_⟩
          · exact dvd_mul_of_dvd_right hdvd₁ _
          · exact dvd_mul_of_dvd_right hdvd₂ _
          · intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · refine ⟨Or.inr (Or.inr ⟨hq₁gt, hsq₁⟩), ?_⟩
              intro hbig
              rcases hbig with hbig | hbig
              · exfalso
                omega
              · exfalso
                omega
            · refine ⟨Or.inr (Or.inr ⟨hq₂gt, hsq₂⟩), ?_⟩
              intro hbig
              rcases hbig with hbig | hbig
              · exfalso
                omega
              · exfalso
                omega

end MetaMathlibExt
