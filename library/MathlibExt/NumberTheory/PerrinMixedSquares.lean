/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PerrinMixedGap
import Mathlib.Tactic

/-!
# Positive-index Perrin numbers and squares at negative indices

Run the backward recurrence on both sides of zero. The modular sieve and the index
gap leave two opposite shifts of one pair of small indices. A first difference
modulo 25 excludes every nonzero shift.
-/

namespace MetaMathlibExt.PerrinNegSq

/-- The Perrin term at index $-i$ for an integer $i$. It equals `perrinNeg i` for
nonnegative $i$ and the forward term at $-i$ for negative $i$. -/
@[expose] public def signedValue (i : ℤ) : ℤ :=
  if 0 ≤ i then perrinNeg i.toNat else perrinSequence (-i).toNat

/-- On natural indices the signed backward sequence agrees with `perrinNeg`. -/
public theorem signedValue_natCast (n : ℕ) : signedValue n = perrinNeg n := by
  simp [signedValue]

/-- At the negative of any natural number the signed backward sequence gives the
corresponding forward Perrin term, including the common initial term at zero. -/
public theorem signedValue_neg_natCast (n : ℕ) :
    signedValue (-(n : ℤ)) = perrinSequence n := by
  cases n with
  | zero => exact perrinNeg_bridge.1
  | succ n => simp [signedValue]; omega

private theorem signed_rec (i : ℤ) :
    signedValue (i + 3) = signedValue i - signedValue (i + 2) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
    rw [← Nat.cast_ofNat (R := ℤ) (n := 3), ← Nat.cast_add,
      ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_add,
      signedValue_natCast, signedValue_natCast, signedValue_natCast, perrinNeg.eq_4]
  by_cases hj : i ≤ -3
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -((n + 3 : ℕ) : ℤ) := ⟨(-i-3).toNat, by omega⟩
    rw [show -((n + 3 : ℕ) : ℤ) + 3 = -(n : ℤ) by omega,
      show -((n + 3 : ℕ) : ℤ) + 2 = -((n + 1 : ℕ) : ℤ) by omega,
      signedValue_neg_natCast, signedValue_neg_natCast, signedValue_neg_natCast,
      perrinSequence.eq_4, Nat.cast_add, add_sub_cancel_left]
  interval_cases i <;> decide

/-- Starting at any integer and reading `signedValue` at successive indices gives
an integer sequence satisfying the backward Perrin recurrence. -/
public theorem signed_tail (i : ℤ) : Rec (fun n => signedValue (i + n)) := by
  intro n
  simp only [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
  exact signed_rec (i + n)

/-- The term at integer index $n-6$ of `signedValue` is `value n` for every natural $n$. -/
public theorem signedValue_eq (n : ℕ) : signedValue ((n : ℤ) - 6) = value n := by
  by_cases hn : n < 6
  · interval_cases n <;> decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show ((m + 6 : ℕ) : ℤ) - 6 = m by omega, signedValue_natCast, value_eq]

-- The recurrence can be solved for the first entry, so a period of the natural
-- tail is a period at all integer indices.
private theorem signed_period (p : ℕ) (g : ℤ)
    (h : ∀ i : Fin 3, value (i + p) ≡ value i [ZMOD g]) (i : ℤ) :
    signedValue (i + p) ≡ signedValue i [ZMOD g] := by
  suffices ∀ n : ℕ, ∀ j : ℤ, -6 ≤ j + n →
      signedValue (j + p) ≡ signedValue j [ZMOD g] from this (-i).toNat i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m : ℤ) - 6 := ⟨(j + 6).toNat, by omega⟩
    rw [show (m : ℤ) - 6 + p = ((m + p : ℕ) : ℤ) - 6 by omega,
      signedValue_eq, signedValue_eq]
    exact period p g h m
  | succ n ih =>
    intro j hj
    have he (x : ℤ) : signedValue x = signedValue (x + 3) + signedValue (x + 2) := by
      rw [signed_rec, sub_add_cancel]
    rw [he (j + p), he j, add_right_comm j (p : ℤ) 3, add_right_comm j (p : ℤ) 2]
    exact (ih (j + 3) (by omega)).add (ih (j + 2) (by omega))

private theorem signed_test {a b t u : ℕ} {e : ℤ}
    (h : signedValue ((a : ℤ) - 6 - 3360 * t) =
      e * signedValue ((b : ℤ) - 6 - 3360 * u) ^ 2)
    (p : ℕ) (g : ℤ) (hp : 0 < p) (hd : p ∣ 3360)
    (h0 : ∀ i : Fin 3, value (i + p) ≡ value i [ZMOD g]) :
    test (a % p) (b % p) e g = true := by
  have shift (i : ℤ) (s : ℕ) :
      signedValue (i + (p : ℤ) * s) ≡ signedValue i [ZMOD g] := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      exact (signed_period p g h0 _).trans ih
  have atIndex (m v : ℕ) :
      value (m % p) ≡ signedValue ((m : ℤ) - 6 - 3360 * v) [ZMOD g] := by
    obtain ⟨l, hl⟩ := hd
    have he : (p : ℤ) * ((l * v : ℕ) : ℤ) = 3360 * (v : ℤ) := by
      rw [Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, ← hl]
      norm_num
    have hs := shift ((m : ℤ) - 6 - 3360 * v) (l * v)
    rw [he, sub_add_cancel, signedValue_eq] at hs
    exact (reduce p g hp h0 m).trans hs
  rw [test, beq_iff_eq]
  exact (atIndex a t).trans ((congrArg (fun z => z % g) h).trans
    (((atIndex b u).pow 2).mul_left e).symm)

/-- Suppose $e=1$ or $-1$ and $f(i)=e f(j)^2$ in the signed backward Perrin sequence.
Then the least nonnegative residues of $i+6$ and $j+6$ modulo 3360 satisfy `Good`
with sign $e$. -/
public theorem signed_sieve {i j e : ℤ} (he : e = 1 ∨ e = -1)
    (h : signedValue i = e * signedValue j ^ 2) :
    Good ((i + 6) % 3360).toNat ((j + 6) % 3360).toNat e := by
  have rep (x : ℤ) : ∃ a t : ℕ, x = (a : ℤ) - 6 - 3360 * t :=
    ⟨x.toNat + 3359 * (-x).toNat + 6, (-x).toNat, by omega⟩
  obtain ⟨a, t, rfl⟩ := rep i
  obtain ⟨b, u, rfl⟩ := rep j
  have rem (m v : ℕ) :
      (((m : ℤ) - 6 - 3360 * v + 6) % 3360).toNat = m % 3360 := by omega
  rw [rem, rem]
  exact sieve_of_tests he
    (signed_test h 48 35 (by decide) (by decide) (by decide +kernel))
    (signed_test h 240 1925 (by decide) (by decide) (by decide +kernel))
    (signed_test h 3360 274603492609600 (by decide) (by decide) (by decide +kernel))

private theorem jump_obstruction : ∀ a b : Fin 36, value a = value b ^ 2 →
    (jump value a + 2 * value b * jump value b) % 25 ≠ 0 := by
  decide +kernel

-- The same multiplier applies on both tails. On the left we move from the
-- original index to the reduced one, and on the right in the other direction.
private theorem mixed_positive_shift {a b t : ℕ} (ha : a ≤ 35) (hb : b ≤ 35)
    (hv : value a = value b ^ 2) (ht : 0 < t)
    (he : signedValue ((a : ℤ) - 6 - ↑(1680 * t)) = value (b + 1680 * t) ^ 2) : False := by
  obtain ⟨d, u, hd, hd25, hu, hm⟩ := lift_jump ht
  let p := 1680 * t
  let i := (a : ℤ) - 6 - p
  let F (n : ℕ) := signedValue (i + n)
  let G (n : ℕ) := signedValue ((b : ℤ) - 6 + n)
  obtain ⟨x, _, hx⟩ := hm F (signed_tail i)
  obtain ⟨y, _, hy⟩ := hm G (signed_tail (b - 6 : ℤ))
  have hF (n : ℕ) : F (n + p) = value (a + n) := by
    unfold F i
    rw [show (a : ℤ) - 6 - p + ↑(n + p) = ↑(a + n) - (6 : ℤ) by omega, signedValue_eq]
  have hG (n : ℕ) : G n = value (b + n) := by
    unfold G
    rw [show (b : ℤ) - 6 + n = ↑(b + n) - (6 : ℤ) by omega, signedValue_eq]
  have hmod (n : ℕ) : F n ≡ value (a + n) [ZMOD 25] := by
    rw [← hF, Int.modEq_iff_dvd, (hx n).1, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hd25 _
  have hJ : jump F 0 ≡ jump value a [ZMOD 25] := by
    simpa [jump] using (((hmod 0).mul_left 10).add ((hmod 1).mul_left 13)).add
      ((hmod 2).mul_left 8)
  have hJ' : jump G 0 = jump value b := by simp [jump, hG]
  have hx0 : value a = signedValue i + d * x 0 := by
    have h := (hx 0).1
    rw [hF, Nat.add_zero, show F 0 = signedValue i by simp [F]] at h
    exact h
  have hy0 : value (b + p) = value b + d * y 0 := by
    simpa only [hG, Nat.zero_add, Nat.add_zero] using (hy 0).1
  have hc : x 0 + 2 * value b * y 0 = -(d * y 0 ^ 2) := by
    change signedValue i = value (b + p) ^ 2 at he
    rw [hy0] at he
    apply mul_left_cancel₀ hd
    linear_combination hv - hx0 - he
  apply jump_obstruction ⟨a, by omega⟩ ⟨b, by omega⟩ hv
  apply Int.dvd_iff_emod_eq_zero.mp
  apply hu.symm.dvd_of_dvd_mul_left
  change 25 ∣ u * (jump value a + 2 * value b * jump value b)
  rw [mul_add, mul_left_comm u (2 * value b), ← Int.modEq_zero_iff_dvd]
  have hxm := (hx 0).2.trans (hJ.mul_left u)
  have hym := (hy 0).2
  rw [hJ'] at hym
  refine (hxm.add (hym.mul_left (2 * value b))).symm.trans ?_
  rw [hc, Int.modEq_zero_iff_dvd, dvd_neg]
  exact dvd_mul_of_dvd_left hd25 _

-- With no shift, the two positive indices lie on opposite sides of entry six.
private theorem small_forward : ∀ a : Fin 6, ∀ b : Fin 36,
    6 < b.val → value a ≠ value b ^ 2 := by
  decide +kernel

private theorem mixed_displacement {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hgap : |(n : ℤ) - m| < 1640) (he : (perrinSequence n : ℤ) = perrinNeg m ^ 2) :
    False := by
  have hs := signed_sieve (i := -(n : ℤ)) (j := m) (e := 1) (Or.inl rfl)
    (by rw [signedValue_neg_natCast, signedValue_natCast, one_mul, he])
  let a := ((-(n : ℤ) + 6) % 3360).toNat
  let b := (((m : ℤ) + 6) % 3360).toNat
  obtain ⟨ha, hb, hv, _⟩ := (hs : Good a b 1)
  rw [one_mul] at hv
  rw [abs_lt] at hgap
  -- Both sums are congruent modulo 3360, and their difference has modulus below 1698.
  have heq : (m : ℤ) - n = (a : ℤ) + b - 12 := by
    unfold a b at *
    omega
  let t := (m + 6) / 3360 * 2
  have hp : m + 6 = b + 1680 * t := by unfold t b; omega
  by_cases ht : t = 0
  · exact small_forward ⟨a, by omega⟩ ⟨b, by omega⟩ (by change 6 < b; omega) hv
  apply mixed_positive_shift ha hb hv (Nat.pos_of_ne_zero ht)
  rw [show (a : ℤ) - 6 - ↑(1680 * t) = -(n : ℤ) by omega, signedValue_neg_natCast,
    ← hp, value_eq, he]

end MetaMathlibExt.PerrinNegSq

namespace MetaMathlibExt

open PerrinNegSq

/-- **No positive-index Perrin number is the square of a negative-index one.** Let $R_n$ denote
the $n$-th term of the Perrin sequence and $R_{-m}$ the term at index $-m$ of its backward
extension to negative indices. For all positive integers $n$ and $m$, $R_n \ne R_{-m}^2$.

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Theorem 3
(`integers-2025-A70-thm-3`). -/
public theorem perrinSequence_ne_perrinNeg_sq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (perrinSequence n : ℤ) ≠ perrinNeg m ^ 2 := by
  intro he
  have hg := (mixed_gap (h := n) (k := m) (r := 1) (Or.inl rfl) (by rw [he, pow_one])).2
  rw [one_mul] at hg
  exact mixed_displacement hn hm hg he

end MetaMathlibExt
