/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo

/-!
# Generalized Motzkin numbers modulo `p` with last digit `p - 1`

For a prime `p > 2` with nonzero discriminant, the two-shift constant-term formula at last
digit `p - 1`, combined with the reflection symmetry of central trinomial coefficients, gives
a congruence for the generalized Motzkin number scaled by a power of the discriminant. The
digit `m < p - 1` precedes a block of `k + 1` digits equal to `p - 1`, and `ℓ = p - 2 - m`,
so that the reflection `r ↦ p - 1 - r` exchanges `m + 1` with `ℓ` and `m` with `ℓ + 1`.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  INTEGERS 26 (2026), Article A22, Proposition 5(iii), proved via the digit decomposition
  (Lemma 1) and the reflection symmetry (Theorem 1).
-/

namespace MetaMathlibExt

/-- **Generalized Motzkin numbers modulo $p$ with last digit $p - 1$.** For integers $a$, $b$ let
$T_r$ and $M_r$ be the constant terms of $(a x^{-1} + b + a x)^r$ and of
$(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized central trinomial coefficients and generalized
Motzkin numbers. Let $p > 2$ be a prime with $D = b^2 - 4a^2 \not\equiv 0 \pmod p$, let
$q$, $m$, $k$ be natural numbers with $m < p - 1$, and put $\ell = p - 2 - m$. If
$n = ((qp + m)p^k + p^k - 1)p + p - 1$, that is, $n$ is obtained from $q$ by appending the base-$p$
digits $m$, then $k + 1$ digits $p - 1$, then
$$
D^{(p-1)/2} \cdot 2a^2 M_n \equiv
D^{m+1} \, T_q \left( b \, T_\ell - T_{p-1}^{k+1} \, T_{\ell+1} \right) \pmod p.
$$

The source states this congruence with a power of the unit $D$ whose exponent may be negative;
here it is multiplied out so that every exponent is nonnegative.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Proposition 5(iii). -/
public theorem generalizedMotzkin_digit_prime_minus_one
    (a b : ℤ) (p q m k n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hdisc : ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p])) (hm : m < p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 1)) :
    let ℓ := p - 2 - m
    (b ^ 2 - 4 * a ^ 2) ^ ((p - 1) / 2) *
        (2 * a ^ 2 * generalizedMotzkin a b n) ≡
      (b ^ 2 - 4 * a ^ 2) ^ (m + 1) * centralTrinomial a b q *
        (b * centralTrinomial a b ℓ -
          centralTrinomial a b (p - 1) ^ (k + 1) *
            centralTrinomial a b (ℓ + 1))
      [ZMOD p]
    := by
  intro ℓ
  have hℓ : ℓ = p - 2 - m := rfl
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (ne_of_gt hp2)
  have hthalf : (p - 1) / 2 = t := by omega
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b
  let T (r : ℕ) : ZMod p := centralTrinomial a b r
  let D : ZMod p := B ^ 2 - 4 * A ^ 2
  let M : ZMod p := generalizedMotzkin a b n
  rw [← ZMod.intCast_eq_intCast_iff, hthalf]
  push_cast
  change D ^ t * (2 * A ^ 2 * M) =
    D ^ (m + 1) * T q * (B * T ℓ - T (p - 1) ^ (k + 1) * T (ℓ + 1))
  by_cases hA : A = 0
  · have hDne : B ^ 2 - 4 * A ^ 2 ≠ 0 := by
      have h := hdisc
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero] at h
      push_cast at h
      exact h
    have hB : B ≠ 0 := by
      intro hcon
      apply hDne
      simp [hcon, hA]
    have hfermat : B ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hB
    have hT (r : ℕ) : T r = B ^ r := by
      have ha : (a : ZMod p) = 0 := hA
      simp only [T, B, centralTrinomial_cast_eq_coeff, ha, map_zero, zero_mul, zero_add,
        add_zero, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_true]
    have hTp : T (p - 1) ^ (k + 1) = 1 := by rw [hT, hfermat, one_pow]
    have hinner : B * T ℓ - T (p - 1) ^ (k + 1) * T (ℓ + 1) = 0 := by
      rw [hT ℓ, hT (ℓ + 1), hTp, one_mul, ← pow_succ', sub_self]
    have hLHS : 2 * A ^ 2 * M = 0 := by rw [hA]; simp
    rw [hLHS, mul_zero, hinner, mul_zero]
  · let c (i : ℕ) : ℤ :=
      if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
    have hcarry : 2 * a ^ 2 * generalizedMotzkin a b n ≡
        centralTrinomial a b q *
          (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
            ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 1)) +
            centralTrinomial a b (m + 1) * b) [ZMOD p] := by
      have hp1 : p - (p - 1) = 1 := by omega
      rw [generalizedMotzkin_centralTrinomial_relation]
      simpa [c, hp1, Finset.sum_range_succ, ← sub_eq_add_neg, two_mul b] using
        centralTrinomial_two_shift_digit_decomposition a b c p q m k (p - 1) n hp hp2 hm
          (by omega) hn
    rw [← ZMod.intCast_eq_intCast_iff] at hcarry
    push_cast at hcarry
    have hcarry' : 2 * A ^ 2 * M =
        T q * (-D * T m * T (p - 1) ^ (k + 1) + T (m + 1) * B) := by
      dsimp only [A, B, M, T, D]
      rw [hcarry, pow_succ _ k]
      ring
    -- Use the smaller of two complementary indices in the reflection formula.
    have hsym (i j : ℕ) (hij : i + j = p - 1) : D ^ t * T i = D ^ i * T j := by
      have mirror (r s : ℕ) (hrs : r + s = p - 1) (hr : r ≤ t) :
          T s = D ^ (t - r) * T r := by
        have h := centralTrinomial_mod_prime_symmetry a b p r hp hp2 (by omega)
        rw [show p - 1 - r = s by omega, hthalf, ← ZMod.intCast_eq_intCast_iff] at h
        push_cast at h
        exact h
      by_cases hi : i ≤ t
      · rw [mirror i j hij hi, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
      · rw [mirror j i (by omega) (by omega), ← mul_assoc, ← pow_add,
          show t + (t - j) = i by omega]
    have hsym1 := hsym (m + 1) ℓ (by omega)
    have hsym2 := hsym m (ℓ + 1) (by omega)
    have hsym2' : D ^ t * D * T m = D ^ (m + 1) * T (ℓ + 1) := by
      rw [pow_succ]
      linear_combination D * hsym2
    linear_combination (D ^ t) * hcarry' + (T q * B) * hsym1 -
      (T q * T (p - 1) ^ (k + 1)) * hsym2'

end MetaMathlibExt
