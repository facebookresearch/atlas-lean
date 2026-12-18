/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RepetendTable.PrimePowerValuation

/-!
# Powers of `b ^ y % p ^ i` that differ by one

For a prime `p` with `p % 6 = 1`, `0 < j` and `2 * j ≤ i`, let `b` have order `6 * p ^ j` modulo
`n = p ^ i`. `MetaMathlibExt.pow_mod_eq_pow_mod_add_one` shows that for exponents `d` and `k` with
the residues of its statement modulo `6` and modulo `p ^ j`, the powers of `B = b ^ y % n` satisfy
`B ^ k % n = B ^ d % n + 1`. `MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt` is the case
`k < 6 * p ^ j`, as the source states it.

## Implementation notes

The proof works with `x = b` in `ZMod n` and the exponents `K = y * k` and `D = y * d`, since
`B ^ k = b ^ (y * k)` modulo `n`. With `z = x ^ 2 - x + 1`, the order of `b` gives `z ^ 2 = 0` and
`p ^ j * z = 0` (from `MetaMathlibExt.padicValNat_sq_sub_add_one_of_orderOf_eq`), so
`x ^ 6 = 1 + Z` with `Z = -2 * z * (x + 1)` and `Z ^ 2 = 0`, and `(1 + Z) ^ v = 1 + v * Z` by
Mathlib's `Polynomial.eval_add_of_sq_eq_zero`. The congruence of `k` modulo `p ^ j`
then gives `(K - D * x) * z = 0` or `(K - D * (1 - x)) * z = 0`, according as `K ≡ 1` or `K ≡ 5`
modulo `6`, and in each case `3 * (x ^ K - x ^ D - 1)` is a combination of this relation and of
`z ^ 2 = 0`. Since `3` is a unit modulo `n`, `x ^ K = x ^ D + 1`. The residue `B ^ d % n` is not
`n - 1`, since `B ^ k` is a unit, so the identity holds for the residues themselves.

## References

* [R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*
  (Lemma 11, p. 18)][booth2025matched]
-/

namespace MetaMathlibExt

@[expose] public section

/-- For `x` in a commutative ring in which `3` is a unit, put
`z = x ^ 2 - x + 1`, with `z ^ 2 = 0`. If `K ≡ 1` and `D ≡ 2` modulo `6` and
`(K - D * x) * z = 0`, then `x ^ K = x ^ D + 1`. -/
private theorem pow_eq_pow_add_one_of_one_two {R : Type*} [CommRing R] (x : R)
    (h3 : IsUnit (3 : R)) (hz : (x ^ 2 - x + 1) ^ 2 = 0) (K D : ℕ) (hK : K % 6 = 1)
    (hD : D % 6 = 2) (h : ((K : R) - (D : R) * x) * (x ^ 2 - x + 1) = 0) :
    x ^ K = x ^ D + 1 := by
  have hZ : (-2 * (x ^ 2 - x + 1) * (x + 1)) ^ 2 = 0 := by
    linear_combination 4 * (x + 1) ^ 2 * hz
  have h6 : x ^ 6 = 1 + -2 * (x ^ 2 - x + 1) * (x + 1) := by
    linear_combination (x + 1) ^ 2 * hz
  have hpow (Z : R) (hZ : Z ^ 2 = 0) (m : ℕ) : (1 + Z) ^ m = 1 + (m : R) * Z := by
    simpa [Polynomial.derivative_X_pow] using
      Polynomial.eval_add_of_sq_eq_zero (Polynomial.X ^ m) 1 Z hZ
  obtain ⟨v, rfl⟩ : ∃ v, K = 6 * v + 1 := ⟨K / 6, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, D = 6 * w + 2 := ⟨D / 6, by omega⟩
  rw [pow_add, pow_mul, h6, hpow _ hZ v, pow_add, pow_mul, h6, hpow _ hZ w]
  push_cast at h
  have h3P : (3 : R) * (((1 : R) + (v : R) * (-2 * (x ^ 2 - x + 1) * (x + 1))) * x ^ 1 -
      (((1 : R) + (w : R) * (-2 * (x ^ 2 - x + 1) * (x + 1))) * x ^ 2 + 1)) = 0 := by
    linear_combination (1 - 2 * x) * h + (6 * (w : R) * x - 6 * v - 4) * hz
  exact sub_eq_zero.mp ((h3.mul_right_eq_zero).mp h3P)

/-- For `x` in a commutative ring in which `3` is a unit, put
`z = x ^ 2 - x + 1`, with `z ^ 2 = 0`. If `K ≡ 5` and `D ≡ 4` modulo `6` and
`(K - D * (1 - x)) * z = 0`, then `x ^ K = x ^ D + 1`. -/
private theorem pow_eq_pow_add_one_of_five_four {R : Type*} [CommRing R] (x : R)
    (h3 : IsUnit (3 : R)) (hz : (x ^ 2 - x + 1) ^ 2 = 0) (K D : ℕ) (hK : K % 6 = 5)
    (hD : D % 6 = 4) (h : ((K : R) - (D : R) * (1 - x)) * (x ^ 2 - x + 1) = 0) :
    x ^ K = x ^ D + 1 := by
  have hZ : (-2 * (x ^ 2 - x + 1) * (x + 1)) ^ 2 = 0 := by
    linear_combination 4 * (x + 1) ^ 2 * hz
  have h6 : x ^ 6 = 1 + -2 * (x ^ 2 - x + 1) * (x + 1) := by
    linear_combination (x + 1) ^ 2 * hz
  have hpow (Z : R) (hZ : Z ^ 2 = 0) (m : ℕ) : (1 + Z) ^ m = 1 + (m : R) * Z := by
    simpa [Polynomial.derivative_X_pow] using
      Polynomial.eval_add_of_sq_eq_zero (Polynomial.X ^ m) 1 Z hZ
  obtain ⟨v, rfl⟩ : ∃ v, K = 6 * v + 5 := ⟨K / 6, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, D = 6 * w + 4 := ⟨D / 6, by omega⟩
  rw [pow_add, pow_mul, h6, hpow _ hZ v, pow_add, pow_mul, h6, hpow _ hZ w]
  push_cast at h
  have h3P : (3 : R) * (((1 : R) + (v : R) * (-2 * (x ^ 2 - x + 1) * (x + 1))) * x ^ 5 -
      (((1 : R) + (w : R) * (-2 * (x ^ 2 - x + 1) * (x + 1))) * x ^ 4 + 1)) = 0 := by
    linear_combination -(2 - x) * h + (-6 * x ^ 4 * (v : R) - 12 * x ^ 3 * v + 6 * x ^ 3 * w -
      6 * x ^ 2 * v + 12 * x ^ 2 * w + 6 * x * v + 6 * x * w + 3 * x + 12 * v - 12 * w - 1) * hz
  exact sub_eq_zero.mp ((h3.mul_right_eq_zero).mp h3P)

/-- For a base `c` of order `6 * p ^ j` modulo `p ^ i`, with `0 < j` and `2 * j ≤ i`, the element
`z = c ^ 2 - c + 1` of `ZMod (p ^ i)` satisfies `p ^ j * z = 0` and `z ^ 2 = 0`. These are the first
two parts of the private `cyclotomic_annihilator` of
`MathlibExt.NumberTheory.RepetendTableRepetendColumnsEqOfCrtSq`. -/
private theorem sq_sub_add_one_annihilator (p i j c : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hj : 0 < j) (hij : 2 * j ≤ i) (hc : 1 ≤ c)
    (horder : orderOf (c : ZMod (p ^ i)) = 6 * p ^ j) :
    (p ^ j : ZMod (p ^ i)) * ((c : ZMod (p ^ i)) ^ 2 - c + 1) = 0 ∧
    ((c : ZMod (p ^ i)) ^ 2 - c + 1) ^ 2 = 0 := by
  have hval := MetaMathlibExt.padicValNat_sq_sub_add_one_of_orderOf_eq p i j c hp hp6 hj hij horder
  rw [Nat.padicValNat_def] at hval
  have hdiv : p ^ (i - j) ∣ c ^ 2 - c + 1 := by
    rw [← hval]
    exact pow_multiplicity_dvd p _
  obtain ⟨t, ht⟩ := hdiv
  have hcc : c ≤ c ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_left c hc
  have hcast : (c : ZMod (p ^ i)) ^ 2 - c + 1 = (p : ZMod (p ^ i)) ^ (i - j) * t := by
    have h := congrArg (fun k : ℕ => (k : ZMod (p ^ i))) ht
    simpa only [Nat.cast_add, Nat.cast_sub hcc, Nat.cast_pow, Nat.cast_one, Nat.cast_mul] using h
  have hi : j + (i - j) = i := by omega
  have hn : (p : ZMod (p ^ i)) ^ i = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  refine ⟨?_, ?_⟩
  · rw [hcast, ← mul_assoc, ← pow_add, hi, hn, zero_mul]
  · rw [hcast, mul_pow, ← pow_mul]
    have he : (i - j) * 2 = i + (i - 2 * j) := by omega
    rw [he, pow_add, hn, zero_mul, zero_mul]

/-- **Powers of $b^y \bmod p^i$ that differ by one, with no bound on the exponent.** Let $p$ be a
prime with $p \equiv 1 \pmod 6$, let $i$ and $j$ be natural numbers with $j \ge 1$ and $i \ge 2j$,
put $n = p^i$ and $Q = p^j$, and let $b$ be a natural number whose multiplicative order modulo $n$
is $6Q$. Let $f \in \{1, -1\}$, let $y$ be a natural number with $y \equiv s \pmod 6$ for some
$s \in \{1, -1\}$, and put $e = 1$ if $sf = 1$ and $e = 5$ if $sf = -1$. Let $d$ be a natural
number with $d \equiv 2f \pmod 6$, and let $k$ be a natural number with $k \equiv f \pmod 6$ and
$k \equiv b^e d \pmod Q$; no bound is imposed on $k$. Then, with $B = b^y \bmod n$, we have
$B^k \bmod n = (B^d \bmod n) + 1$.

Here $b^5$ stands for $b^{-1}$ modulo $Q$, as $b^6 \equiv 1 \pmod Q$, so $b^e$ is $b^{sf}$ modulo
$Q$.

Source: introduced here, for the identity of [R. J. Booth and D. J. Horton, *Matched Column Sets in
Repetend Tables* (Lemma 11, p. 18)][booth2025matched], which is stated there for $k < 6p^j$, the
range that Table 9 (p. 15) fixes for residues modulo $(Q, 6)$. -/
public theorem pow_mod_eq_pow_mod_add_one (p i j b y d k : ℕ) (f : ℤ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j) (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j)
    (hf : f = 1 ∨ f = -1) (hy : y % 6 = 1 ∨ y % 6 = 5) (hd : (d : ℤ) ≡ 2 * f [ZMOD 6])
    (hk6 : (k : ℤ) ≡ f [ZMOD 6])
    (hkQ : k ≡ b ^ (if (y % 6 = 1 ↔ f = 1) then 1 else 5) * d [MOD p ^ j]) :
    (b ^ y % p ^ i) ^ k % p ^ i = (b ^ y % p ^ i) ^ d % p ^ i + 1 := by
  have hi : 0 < i := by omega
  have hn1 : 1 < p ^ i := Nat.one_lt_pow hi.ne' hp.one_lt
  have : NeZero (p ^ i) := ⟨by omega⟩
  have : Fact (1 < p ^ i) := ⟨hn1⟩
  have hb1 : 1 ≤ b := by
    by_contra h0
    have : b = 0 := by omega
    rw [this, Nat.cast_zero, orderOf_eq_zero_iff'.mpr] at hb
    · have := pow_pos hp.pos j
      omega
    · intro m hm h
      simp [zero_pow hm.ne'] at h
  obtain ⟨hQz, hz⟩ := sq_sub_add_one_annihilator p i j b hp hp6 hj hij hb1 hb
  set x : ZMod (p ^ i) := (b : ZMod (p ^ i)) with hx
  have h3 : IsUnit (3 : ZMod (p ^ i)) := by
    have hcop : Nat.Coprime 3 (p ^ i) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    simpa using (ZMod.isUnit_iff_coprime 3 (p ^ i)).mpr hcop
  have hxu : IsUnit x := by
    have hpos : 0 < orderOf x := by
      rw [hx, hb]
      exact Nat.mul_pos (by decide) (pow_pos hp.pos j)
    exact (orderOf_pos_iff.mp hpos).isUnit
  -- The congruence for `k`, multiplied by `x ^ 2 - x + 1`.
  set e := if (y % 6 = 1 ↔ f = 1) then 1 else 5 with he
  have hkz : ((k : ZMod (p ^ i)) - x ^ e * d) * (x ^ 2 - x + 1) = 0 := by
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.mp hkQ)
    have hcast : ((b ^ e * d : ℕ) : ZMod (p ^ i)) - (k : ZMod (p ^ i)) =
        ((p ^ j : ℕ) : ZMod (p ^ i)) * (t : ZMod (p ^ i)) := by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ i))) ht
      push_cast at this ⊢
      exact this
    push_cast at hcast hQz
    linear_combination (-(t : ZMod (p ^ i))) * hQz - (x ^ 2 - x + 1) * hcast
  -- The residues of `y * k` and `y * d` modulo `6`.
  have hk6' : k % 6 = if f = 1 then 1 else 5 := by
    rcases hf with rfl | rfl
    · have := hk6; simp only [Int.ModEq] at this; simp; omega
    · have := hk6; simp only [Int.ModEq] at this; simp; omega
  have hd6' : d % 6 = if f = 1 then 2 else 4 := by
    rcases hf with rfl | rfl
    · have := hd; simp only [Int.ModEq] at this; simp; omega
    · have := hd; simp only [Int.ModEq] at this; simp; omega
  have hpow : x ^ (y * k) = x ^ (y * d) + 1 := by
    have hx5 : x ^ 5 * (x ^ 2 - x + 1) = (1 - x) * (x ^ 2 - x + 1) := by
      linear_combination ((x - 3) + (x + 2) * (x ^ 2 - x + 1)) * hz
    rcases hf with rfl | rfl <;> rcases hy with hy1 | hy5
    · -- `f = 1`, `y ≡ 1`
      have he1 : e = 1 := by simp [he, hy1]
      rw [he1, pow_one] at hkz
      refine pow_eq_pow_add_one_of_one_two x h3 hz _ _ ?_ ?_ ?_
      · rw [Nat.mul_mod, hy1, hk6']; simp
      · rw [Nat.mul_mod, hy1, hd6']; simp
      · push_cast; linear_combination (y : ZMod (p ^ i)) * hkz
    · -- `f = 1`, `y ≡ 5`
      have he5 : e = 5 := by simp [he, hy5]
      rw [he5] at hkz
      refine pow_eq_pow_add_one_of_five_four x h3 hz _ _ ?_ ?_ ?_
      · rw [Nat.mul_mod, hy5, hk6']; simp
      · rw [Nat.mul_mod, hy5, hd6']; simp
      · push_cast; linear_combination (y : ZMod (p ^ i)) * hkz + (y * d : ZMod (p ^ i)) * hx5
    · -- `f = -1`, `y ≡ 1`
      have he5 : e = 5 := by simp [he, hy1]
      rw [he5] at hkz
      refine pow_eq_pow_add_one_of_five_four x h3 hz _ _ ?_ ?_ ?_
      · rw [Nat.mul_mod, hy1, hk6']; simp
      · rw [Nat.mul_mod, hy1, hd6']; simp
      · push_cast; linear_combination (y : ZMod (p ^ i)) * hkz + (y * d : ZMod (p ^ i)) * hx5
    · -- `f = -1`, `y ≡ 5`
      have he1 : e = 1 := by simp [he, hy5]
      rw [he1, pow_one] at hkz
      refine pow_eq_pow_add_one_of_one_two x h3 hz _ _ ?_ ?_ ?_
      · rw [Nat.mul_mod, hy5, hk6']; simp
      · rw [Nat.mul_mod, hy5, hd6']; simp
      · push_cast; linear_combination (y : ZMod (p ^ i)) * hkz
  -- Back to residues.
  set A := (b ^ y % p ^ i) ^ k % p ^ i
  set C := (b ^ y % p ^ i) ^ d % p ^ i
  have hA : (A : ZMod (p ^ i)) = x ^ (y * k) := by
    simp only [A, ZMod.natCast_mod, Nat.cast_pow, hx, pow_mul]
  have hC : (C : ZMod (p ^ i)) = x ^ (y * d) := by
    simp only [C, ZMod.natCast_mod, Nat.cast_pow, hx, pow_mul]
  have hAC : (A : ZMod (p ^ i)) = ((C + 1 : ℕ) : ZMod (p ^ i)) := by
    rw [hA, Nat.cast_add, hC, Nat.cast_one, hpow]
  have hAlt : A < p ^ i := Nat.mod_lt _ (by omega)
  have hClt : C < p ^ i := Nat.mod_lt _ (by omega)
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hAC
  rw [Nat.mod_eq_of_lt hAlt] at hmod
  rcases Nat.lt_or_ge (C + 1) (p ^ i) with hlt | hge
  · rwa [Nat.mod_eq_of_lt hlt] at hmod
  · have hCeq : C + 1 = p ^ i := by omega
    rw [hCeq, Nat.mod_self] at hmod
    have h0 : x ^ (y * k) = 0 := by rw [← hA, hmod, Nat.cast_zero]
    exact absurd h0 (hxu.pow _).ne_zero

-- The bound `hk` is not needed: the identity is `pow_mod_eq_pow_mod_add_one`, for every `k`
-- with the stated residues.
set_option linter.unusedVariables false in
/-- **Powers of $b^y \bmod p^i$ that differ by one.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $i$ and $j$ be natural numbers with $j \ge 1$ and $i \ge 2j$, put $n = p^i$ and $Q = p^j$, and
let $b$ be a natural number whose multiplicative order modulo $n$ is $6Q$. Let $f \in \{1, -1\}$,
let $y$ be a natural number with $y \equiv s \pmod 6$ for some $s \in \{1, -1\}$, and put $e = 1$
if $sf = 1$ and $e = 5$ if $sf = -1$. Let $d$ be a natural number with $d \equiv 2f \pmod 6$, and
let $k < 6Q$ be a natural number with $k \equiv f \pmod 6$ and $k \equiv b^e d \pmod Q$. Then, with
$B = b^y \bmod n$, we have $B^k \bmod n = (B^d \bmod n) + 1$.

Here $b^5$ stands for $b^{-1}$ modulo $Q$, as $b^6 \equiv 1 \pmod Q$, so $b^e$ is $b^{sf}$ modulo
$Q$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 11 (`integers-2025-A26-lem-11`). -/
@[nolint unusedArguments]
public theorem pow_mod_eq_pow_mod_add_one_of_crt (p i j b y d k : ℕ) (f : ℤ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j) (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j)
    (hf : f = 1 ∨ f = -1) (hy : y % 6 = 1 ∨ y % 6 = 5) (hd : (d : ℤ) ≡ 2 * f [ZMOD 6])
    (hk : k < 6 * p ^ j) (hk6 : (k : ℤ) ≡ f [ZMOD 6])
    (hkQ : k ≡ b ^ (if (y % 6 = 1 ↔ f = 1) then 1 else 5) * d [MOD p ^ j]) :
    (b ^ y % p ^ i) ^ k % p ^ i = (b ^ y % p ^ i) ^ d % p ^ i + 1 :=
  pow_mod_eq_pow_mod_add_one p i j b y d k f hp hp6 hj hij hb hf hy hd hk6 hkQ

end

end MetaMathlibExt
