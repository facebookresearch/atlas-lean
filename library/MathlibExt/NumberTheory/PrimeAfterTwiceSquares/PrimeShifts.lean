/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local obstructions to prime shifts by twice a square

Suppose `n - 2*x^2` is prime for every `x : ℕ` with `2*x^2 < n`. If `n > 2`, then for some
`t : ℕ` either `2*n = t^2 + 1` or `2*n + 2 = t^2`. Every odd prime `p` with `p^2 + 1 < 2*n`
has Legendre symbol `(2n/p) = -1`.
-/

namespace MathlibExt.NumberTheory.TwiceSquareShifts

private theorem not_factored {n : ℕ}
    (hp : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime)
    (x a b : ℤ) (ha : 1 < a) (hb : 1 < b)
    (he : (n : ℤ) = 2 * x ^ 2 + a * b) : False := by
  have hs : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
    rcases le_or_gt 0 x with h | h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg h]
  have ht : 2 * x.natAbs ^ 2 < n := by
    exact_mod_cast (show 2 * (x.natAbs : ℤ) ^ 2 < n by
      rw [hs, he]
      linarith [mul_pos (show 0 < a by omega) (show 0 < b by omega)])
  have hf : ((n - 2 * x.natAbs ^ 2 : ℕ) : ℤ) = a * b := by
    rw [Nat.cast_sub ht.le]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hs, he]
    ring
  have hF := congrArg Int.natAbs hf
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at hF
  have hP := hp _ ht
  rw [hF] at hP
  have ha' : (a.natAbs : ℤ) = a := by simp [abs_of_pos (show 0 < a by omega)]
  have hb' : (b.natAbs : ℤ) = b := by simp [abs_of_pos (show 0 < b by omega)]
  rcases Nat.prime_mul_iff.mp hP with h | h <;> omega

/-- If `n > 2` and all positive `n - 2*x^2` are prime for natural `x`, then `2*n` is
one more than a square or two less than a square. -/
public theorem near_square_of_prime_shifts {n : ℕ} (hn : 2 < n)
    (hp : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) :
    (∃ t : ℕ, 2 * n = t ^ 2 + 1) ∨ (∃ t : ℕ, 2 * n + 2 = t ^ 2) := by
  have hnP : n.Prime := by simpa using hp 0 (by simpa using (show 0 < n by omega))
  obtain ⟨j, hj⟩ := hnP.odd_of_ne_two (by omega)
  let m := j.sqrt
  have h₀ : m ^ 2 ≤ j := Nat.sqrt_le' j
  have h₁ : j < (m + 1) ^ 2 := Nat.lt_succ_sqrt' j
  have hm : 2 * m ^ 2 < n := by omega
  have hmP := (hp m hm).one_lt
  let r : ℤ := n - 2 * (m : ℤ) ^ 2
  let q : ℤ := 2 * ((m : ℤ) + 1) ^ 2 - n
  have hj' : (n : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
  have h₁' : (j : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast h₁
  have hr : 1 < r := by
    have hr' : ((n - 2 * m ^ 2 : ℕ) : ℤ) = r := by
      simp only [r, Nat.cast_sub hm.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [← hr']
    exact_mod_cast hmP
  have hq : 0 < q := by dsimp [q]; omega
  have hra : 2 * (m : ℤ) ≤ r := by
    by_contra! h
    apply not_factored hp ((m : ℤ) - r) r (4 * m - 2 * r + 1) hr (by omega)
    dsimp [r]
    ring
  have hrb : r ≠ 2 * (m : ℤ) := by dsimp [r]; omega
  have hcases : q = 1 ∨ 2 * (m : ℤ) + 1 ≤ q := by
    by_contra! h
    apply not_factored hp ((m : ℤ) + 1 - q) q (4 * (m + 1) - 2 * q - 1)
      (by omega) (by omega)
    dsimp [q]
    ring
  rcases hcases with h | h
  · right
    use 2 * (m + 1)
    exact_mod_cast (show 2 * (n : ℤ) + 2 = (2 * ((m : ℤ) + 1)) ^ 2 by
      dsimp [q] at h
      nlinarith)
  · left
    use 2 * m + 1
    have hs : r + q = 4 * (m : ℤ) + 2 := by dsimp [r, q]; ring
    have he : r = 2 * (m : ℤ) + 1 := by omega
    exact_mod_cast (show 2 * (n : ℤ) = (2 * (m : ℤ) + 1) ^ 2 + 1 by
      dsimp [r] at he
      nlinarith)

/-- If every positive `n - 2*x^2` is prime for natural `x`, then `2*n` is a quadratic
nonresidue modulo each odd prime `p` satisfying `p^2 + 1 < 2*n`. -/
public theorem legendreSym_eq_neg_one_of_small_prime {n p : ℕ} [Fact p.Prime] (ho : p ≠ 2)
    (hb : p ^ 2 + 1 < 2 * n)
    (hp : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) :
    legendreSym p (2 * (n : ℤ)) = -1 := by
  have pp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := pp.odd_of_ne_two ho
  have ht : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 h
    exact ho ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 hd)
  apply (legendreSym.eq_neg_one_iff _).2
  rintro ⟨s, hs⟩
  let z := s / 2
  have hz : 2 * z = s := by dsimp [z]; rw [mul_comm, div_mul_cancel₀ _ ht]
  have hz' : (n : ZMod p) = 2 * z ^ 2 := by
    apply mul_left_cancel₀ ht
    calc
      2 * (n : ZMod p) = s * s := by simpa using hs
      _ = 2 * (2 * z ^ 2) := by rw [← hz]; ring
  let x := z.valMinAbs.natAbs
  have hx : x ≤ k := by
    have hh : x ≤ p / 2 := ZMod.natAbs_valMinAbs_le z
    omega
  have hsq : (x : ZMod p) ^ 2 = z ^ 2 := by
    dsimp [x]
    rw [ZMod.natCast_natAbs_valMinAbs]
    split <;> simp
  have hlarge : 2 * x ^ 2 + p < n := by
    rw [hk] at hb ⊢
    nlinarith [Nat.pow_le_pow_left hx 2]
  have hlt : 2 * x ^ 2 < n := by omega
  have hd : p ∣ n - 2 * x ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    simp only [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hsq, hz', sub_self]
  have he := (Nat.prime_dvd_prime_iff_eq pp (hp x hlt)).1 hd
  omega

end MathlibExt.NumberTheory.TwiceSquareShifts
