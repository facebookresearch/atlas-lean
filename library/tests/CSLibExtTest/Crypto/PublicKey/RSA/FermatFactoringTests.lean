/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.FermatFactoring
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Fermat factoring of RSA moduli with close primes

* Every two distinct primes are the primes of an RSA key, with `e = d = 1`, so the theorem's
  clauses for RSA keys cover every product of two distinct primes.
* The key with the odd primes `101` and `103` has modulus `10403`, and
  `|p - q| = 2 < 2 * 10403 ^ (1 / 4)`. By `fermat_factoring_close_primes`,
  `⌈√10403⌉ = 102 = (101 + 103) / 2`, the roots of `X ^ 2 - 2 * 102 * X + 10403` are `101` and
  `103`, and `fermatFactor 10403 = (101, 103)`, as direct computation confirms. On the
  distribution that always draws this key, the algorithm that outputs `fermatFactor N` wins the
  factoring experiment with probability `1`: the experiment always outputs `true`, and the
  factoring advantage is `1`.
* For the key with the primes `1000003` and `1000033`, whose modulus `1000036000099` has thirteen
  digits, `fermatFactor` outputs the two primes, by the theorem and by direct computation.
* The closeness hypothesis is needed: the key with the odd primes `3` and `11` has modulus `33`,
  and `|p - q| = 8` is not below `2 * 33 ^ (1 / 4)`. There `⌈√33⌉ = 6`, while `(3 + 11) / 2 = 7`,
  and `fermatFactor 33 = (5, 7)` does not factor `33`; on the distribution that always draws this
  key, the algorithm wins the factoring experiment with probability `0`.
* The oddness hypothesis is needed: the key with the primes `2` and `3` has modulus `6`, and
  `|p - q| = 1 < 2 * 6 ^ (1 / 4)`. There `⌈√6⌉ = 3` is not `(2 + 3) / 2`, `2` is no root of
  `X ^ 2 - 2 * 3 * X + 6`, and `fermatFactor 6 = (2, 4)` does not factor `6`.
* `fermatFactor` starts from `⌈√M⌉`, also when `M` is a perfect square: `⌈√49⌉ = 7` and
  `fermatFactor 49 = (7, 7)`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.FermatFactoringTests

open Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions Polynomial

/-- The key with primes `101` and `103` (modulus `10403`), `e = 7` and `d = 3643`, so
`e * d = 25501 = 5 * 5100 + 1`, where `5100 = lcm 100 102`. -/
def key101103 : RSA.Key where
  p := 101
  q := 103
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 7
  d := 3643
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `1000003` and `1000033` (modulus `1000036000099`), `e = 65537` and
`d = 149902609889`, the inverse of `e` modulo `lcm 1000002 1000032`. -/
def keyBig : RSA.Key where
  p := 1000003
  q := 1000033
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 65537
  d := 149902609889
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `3` and `11` (modulus `33`), `e = 3` and `d = 7`, so `e * d = 21`. -/
def key311 : RSA.Key where
  p := 3
  q := 11
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 7
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `2` and `3` (modulus `6`) and `e = d = 1`. -/
def key23 : RSA.Key where
  p := 2
  q := 3
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 1
  d := 1
  hed_p := by decide
  hed_q := by decide

example : key101103.n = 10403 ∧ keyBig.n = 1000036000099 ∧ key311.n = 33 ∧ key23.n = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every two distinct primes are the primes of an RSA key, with `e = d = 1`, so the clauses of
`fermat_factoring_close_primes` for RSA keys cover every product of two distinct primes. -/
example (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ key : RSA.Key, key.p = p ∧ key.q = q ∧ key.n = p * q :=
  ⟨⟨p, q, hp, hq, hpq, 1, 1, Nat.ModEq.refl _, Nat.ModEq.refl _⟩, rfl, rfl, rfl⟩

/-! ### Close odd primes -/

/-- `|101 - 103| = 2 < 2 * 10403 ^ (1 / 4)`, since `10403 ^ (1 / 4) > 1`. -/
theorem close101103 : |(key101103.p : ℝ) - key101103.q| < 2 * (key101103.n : ℝ) ^ (1 / 4 : ℝ) := by
  have h : (1 : ℝ) < (key101103.n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by norm_num [show key101103.n = 10403 from rfl]) (by norm_num)
  have hpq : |(key101103.p : ℝ) - key101103.q| = 2 := by
    norm_num [show key101103.p = 101 from rfl, show key101103.q = 103 from rfl]
  rw [hpq]
  linarith

/-- For the key `101 * 103`: `⌈√10403⌉ = (101 + 103) / 2 = 102`, the roots of
`X ^ 2 - 2 * 102 * X + 10403` are `101` and `103`, and `fermatFactor 10403 = (101, 103)`. -/
example : (⌈√(10403 : ℝ)⌉₊ : ℝ) = 102 ∧
    (X ^ 2 - C (2 * (102 : ℤ)) * X + C 10403).roots = {101, 103} ∧
    fermatFactor 10403 = (101, 103) := by
  obtain ⟨h1, h2, h3⟩ := (fermat_factoring_close_primes (S := Unit)).2.1 key101103 ⟨50, rfl⟩
    ⟨51, rfl⟩ close101103
  have hn : key101103.n = 10403 := rfl
  have hp : key101103.p = 101 := rfl
  have hq : key101103.q = 103 := rfl
  simp only [hn, hp, hq, Nat.cast_ofNat] at h1 h2 h3
  have hceil : ⌈√(10403 : ℝ)⌉₊ = 102 := by
    have : (⌈√(10403 : ℝ)⌉₊ : ℝ) = 102 := by
      rw [h1]
      norm_num
    exact_mod_cast this
  rw [hceil, Nat.cast_ofNat] at h2
  exact ⟨by rw [hceil]; norm_num, h2, h3.trans (by decide)⟩

/-- Direct computation agrees: `Nat.sqrt 10403 = 101`, so `A = 102`, and `b = Nat.sqrt 1 = 1`. -/
example : fermatFactor 10403 = (101, 103) := by
  norm_num [fermatFactor]

/-- On the distribution that always draws the key `101 * 103`, the algorithm that outputs
`fermatFactor N` wins the factoring experiment with probability `1`: the experiment always outputs
`true`, and the factoring advantage is `1`. -/
example : factorGame (PMF.pure key101103) (fun N (_ : Unit) => fermatFactor N) = PMF.pure true ∧
    factorAdvantage (PMF.pure key101103) (fun N (_ : Unit) => fermatFactor N) = 1 := by
  have h := (fermat_factoring_close_primes (S := Unit)).2.2 (PMF.pure key101103)
    fun key hkey => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hkey
      subst hkey
      exact ⟨⟨50, rfl⟩, ⟨51, rfl⟩, close101103⟩
  refine ⟨h, ?_⟩
  rw [factorAdvantage, h]
  simp

/-- `|1000003 - 1000033| = 30 < 2 * 1000036000099 ^ (1 / 4)`, since
`1000036000099 > 10 ^ 12 = 1000 ^ 4`. -/
theorem closeBig : |(keyBig.p : ℝ) - keyBig.q| < 2 * (keyBig.n : ℝ) ^ (1 / 4 : ℝ) := by
  have h : (1000 : ℝ) ≤ (keyBig.n : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : ((1000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1000 := by
      rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 4),
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    rw [← h4]
    exact Real.rpow_le_rpow (by positivity) (by norm_num [show keyBig.n = 1000036000099 from rfl])
      (by norm_num)
  have hpq : |(keyBig.p : ℝ) - keyBig.q| = 30 := by
    norm_num [show keyBig.p = 1000003 from rfl, show keyBig.q = 1000033 from rfl]
  rw [hpq]
  linarith

/-- For the key `1000003 * 1000033`, Fermat's method outputs the two primes. -/
example : fermatFactor 1000036000099 = (1000003, 1000033) :=
  ((fermat_factoring_close_primes (S := Unit)).2.1 keyBig ⟨500001, rfl⟩ ⟨500016, rfl⟩
    closeBig).2.2

/-- Direct computation agrees. -/
example : fermatFactor 1000036000099 = (1000003, 1000033) := by
  norm_num [fermatFactor]

/-! ### Far primes: the closeness hypothesis is needed -/

/-- `|3 - 11| = 8` is not below `2 * 33 ^ (1 / 4)`, since `33 ^ (1 / 4) < 256 ^ (1 / 4) = 4`. -/
example : ¬|(key311.p : ℝ) - key311.q| < 2 * (key311.n : ℝ) ^ (1 / 4 : ℝ) := by
  have h : (key311.n : ℝ) ^ (1 / 4 : ℝ) < 4 := by
    have h4 : ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 4 := by
      rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 4),
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    conv_rhs => rw [← h4]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num [show key311.n = 33 from rfl])
      (by norm_num)
  have hpq : |(key311.p : ℝ) - key311.q| = 8 := by
    norm_num [show key311.p = 3 from rfl, show key311.q = 11 from rfl]
  rw [hpq]
  linarith

/-- `⌈√33⌉ = 6`, while `(3 + 11) / 2 = 7`. -/
example : ⌈√(33 : ℝ)⌉₊ = 6 := by
  have h := ceil_sqrt_natCast_eq_ite 33
  norm_num at h
  exact h

/-- `fermatFactor 33 = (5, 7)`, and `5 * 7 = 35`, so it does not factor `33`. -/
example : fermatFactor 33 = (5, 7) ∧ ¬IsFactorization 33 (5, 7) := by
  refine ⟨by norm_num [fermatFactor], ?_⟩
  decide

/-- Fermat's method wins the factoring experiment on the key `3 * 11` with probability `0`. -/
example : factorAdvantage (PMF.pure key311) (fun N (_ : Unit) => fermatFactor N) = 0 := by
  have h : fermatFactor key311.n = (5, 7) := by
    rw [show key311.n = 33 from rfl]
    norm_num [fermatFactor]
  have hfalse : ¬IsFactorization key311.n (5, 7) := by
    rw [show key311.n = 33 from rfl]
    decide
  have hmap : ((Cslib.Probability.PMF.uniformOfFintype Unit).map fun s : Unit =>
      decide (IsFactorization key311.n ((fun N (_ : Unit) => fermatFactor N) key311.n s))) =
      PMF.pure false := by
    simp only [h, hfalse, decide_false]
    exact PMF.map_const _ false
  rw [factorAdvantage, factorGame, PMF.pure_bind, hmap]
  simp

/-! ### Even primes: the oddness hypothesis is needed -/

/-- `|2 - 3| = 1 < 2 * 6 ^ (1 / 4)`, since `6 ^ (1 / 4) > 1`, but `2` is even. -/
example : |(key23.p : ℝ) - key23.q| < 2 * (key23.n : ℝ) ^ (1 / 4 : ℝ) ∧ ¬Odd key23.p := by
  refine ⟨?_, by decide⟩
  have h : (1 : ℝ) < (key23.n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_lt_rpow (by norm_num [show key23.n = 6 from rfl]) (by norm_num)
  have hpq : |(key23.p : ℝ) - key23.q| = 1 := by
    norm_num [show key23.p = 2 from rfl, show key23.q = 3 from rfl]
  rw [hpq]
  linarith

/-- `⌈√6⌉ = 3`, which is not `(2 + 3) / 2`; `2` is no root of `X ^ 2 - 2 * 3 * X + 6`; and
`fermatFactor 6 = (2, 4)`, which does not factor `6`. -/
example : ⌈√(6 : ℝ)⌉₊ = 3 ∧ ((3 : ℕ) : ℝ) ≠ ((2 : ℝ) + 3) / 2 ∧
    ¬(X ^ 2 - C (2 * (3 : ℤ)) * X + C 6).IsRoot 2 ∧
    fermatFactor 6 = (2, 4) ∧ ¬IsFactorization 6 (2, 4) := by
  refine ⟨?_, by norm_num, by norm_num [IsRoot], by norm_num [fermatFactor], by decide⟩
  have h := ceil_sqrt_natCast_eq_ite 6
  norm_num at h
  exact h

/-! ### A perfect square -/

/-- On the perfect square `49`, `fermatFactor` starts from `⌈√49⌉ = 7` and finds `b = 0`. -/
example : ⌈√(49 : ℝ)⌉₊ = 7 ∧ fermatFactor 49 = (7, 7) := by
  refine ⟨?_, by norm_num [fermatFactor]⟩
  have h := ceil_sqrt_natCast_eq_ite 49
  norm_num at h
  exact h

end Cslib.Crypto.PublicKey.RSA.FermatFactoringTests
