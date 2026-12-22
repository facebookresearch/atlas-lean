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
  have hp' : p = 2 * t + 1 := by omega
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
    have hT : ∀ r : ℕ, T r = B ^ r := by
      intro r
      have hA' : (a : ZMod p) = 0 := hA
      let reduce := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p))
      have hmap : reduce (trinomialLaurent a b) =
          LaurentPolynomial.C (b : ZMod p) := by
        unfold trinomialLaurent
        rw [← LaurentPolynomial.single_eq_C_mul_T a (-1),
          ← LaurentPolynomial.single_eq_C_mul_T a 1, ← LaurentPolynomial.single_eq_C b]
        simp only [reduce, map_add, AddMonoidAlgebra.mapRingHom_single]
        simp only [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_zero, mul_one]
        change LaurentPolynomial.C (a : ZMod p) * LaurentPolynomial.T (-1) +
            LaurentPolynomial.C (b : ZMod p) +
            LaurentPolynomial.C (a : ZMod p) * LaurentPolynomial.T 1 = _
        simp [hA']
      have hcast : (centralTrinomial a b r : ZMod p) = (b : ZMod p) ^ r := by
        change (Int.castRingHom (ZMod p)) ((trinomialLaurent a b ^ r).coeff 0) = _
        rw [← AddMonoidAlgebra.coeff_mapRingHom]
        change (reduce (trinomialLaurent a b ^ r)).coeff 0 = _
        rw [map_pow, hmap, ← (LaurentPolynomial.C (R := ZMod p)).map_pow,
          LaurentPolynomial.C_apply]
        exact ite_eq_left rfl
      exact hcast
    have hTp : T (p - 1) ^ (k + 1) = 1 := by rw [hT, hfermat, one_pow]
    have hinner : B * T ℓ - T (p - 1) ^ (k + 1) * T (ℓ + 1) = 0 := by
      rw [hT ℓ, hT (ℓ + 1), hTp, one_mul, ← pow_succ', sub_self]
    have hLHS : 2 * A ^ 2 * M = 0 := by rw [hA]; simp
    rw [hLHS, mul_zero, hinner, mul_zero]
  · have hAcast : (a : ZMod p) ≠ 0 := hA
    have ha0 : a ≠ 0 := by
      intro h
      rw [h] at hAcast
      exact hAcast Int.cast_zero
    let c (i : ℕ) : ℤ :=
      if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
    have hc0 : c 0 = 4 * a ^ 2 - b ^ 2 := by simp [c]
    have hc1 : c 1 = 2 * b := by simp [c]
    have hc2 : c 2 = -1 := by simp [c]
    have hp1 : p - (p - 1) = 1 := by omega
    have hp10 : p - (p - 1) - 1 = 0 := by omega
    have hT0 : centralTrinomial a b 0 = 1 := by
      simp [centralTrinomial, AddMonoidAlgebra.one_def, -LaurentPolynomial.single_eq_C_mul_T]
    have hT1 : centralTrinomial a b 1 = b := by
      simp only [centralTrinomial, trinomialLaurent, pow_one,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, LaurentPolynomial.C_apply]
      norm_num
    have h := constantTermLinearCombination_digit_decomposition a b a (.inl ha0) c
      2 p q m k (p - 1) n hp hp2 (by omega) (by omega) (by omega) hn
    change (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (n + i)) ≡
      centralTrinomial a b q *
        (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          (∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
            c i * centralTrinomial a b (p - 1 + i)) +
          centralTrinomial a b (m + 1) *
            (∑ i ∈ Finset.Icc (p - (p - 1)) 2, c i * centralTrinomial a b (i - (p - (p - 1)))))
      [ZMOD p] at h
    have hsumL : (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (n + i)) =
        (4 * a ^ 2 - b ^ 2) * centralTrinomial a b n +
          2 * b * centralTrinomial a b (n + 1) - centralTrinomial a b (n + 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1, hc2, add_zero]
      ring
    have hsum1 : (∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
        c i * centralTrinomial a b (p - 1 + i)) =
        (4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 1) := by
      have hC0 : min 2 (p - (p - 1) - 1) + 1 = 1 := by omega
      rw [hC0, Finset.sum_range_one, hc0, add_zero]
    have hsum2 : (∑ i ∈ Finset.Icc (p - (p - 1)) 2,
        c i * centralTrinomial a b (i - (p - (p - 1)))) = b := by
      have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      have hIcc : Finset.Icc (p - (p - 1)) 2 = ({1, 2} : Finset ℕ) := by rw [hp1, hIcc12]
      have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
      have e1 : (1 : ℕ) - 1 = 0 := by omega
      have e2 : (2 : ℕ) - 1 = 1 := by omega
      rw [hIcc, hp1, Finset.sum_insert h12, Finset.sum_singleton, hc1, hc2, e1, e2, hT0, hT1]
      ring
    have hterm1 : centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
        (∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
          c i * centralTrinomial a b (p - 1 + i)) =
        centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
          ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 1)) := by
      rw [hsum1]
    have hterm2 : centralTrinomial a b (m + 1) *
        (∑ i ∈ Finset.Icc (p - (p - 1)) 2, c i * centralTrinomial a b (i - (p - (p - 1)))) =
        centralTrinomial a b (m + 1) * b := by
      rw [hsum2]
    have hcarry : (4 * a ^ 2 - b ^ 2) * centralTrinomial a b n +
          2 * b * centralTrinomial a b (n + 1) - centralTrinomial a b (n + 2) ≡
        centralTrinomial a b q *
          (centralTrinomial a b m * centralTrinomial a b (p - 1) ^ k *
            ((4 * a ^ 2 - b ^ 2) * centralTrinomial a b (p - 1)) +
            centralTrinomial a b (m + 1) * b) [ZMOD p] := by
      rw [← hsumL, ← hterm1, ← hterm2]
      exact h
    rw [← generalizedMotzkin_centralTrinomial_relation] at hcarry
    rw [← ZMod.intCast_eq_intCast_iff] at hcarry
    push_cast at hcarry
    have hcarry' : 2 * A ^ 2 * M =
        T q * (T m * T (p - 1) ^ k * ((4 * A ^ 2 - B ^ 2) * T (p - 1)) +
          T (m + 1) * B) := hcarry
    have hfactor : T m * T (p - 1) ^ k * ((4 * A ^ 2 - B ^ 2) * T (p - 1)) =
        -D * T m * T (p - 1) ^ (k + 1) := by
      have hD : D = B ^ 2 - 4 * A ^ 2 := rfl
      rw [pow_succ, hD]
      ring
    rw [hfactor] at hcarry'
    have hsym1 : D ^ t * T (m + 1) = D ^ (m + 1) * T ℓ := by
      by_cases hle : ℓ ≤ t
      · have hle2 : ℓ ≤ (p - 1) / 2 := by omega
        have hidx : p - 1 - ℓ = m + 1 := by omega
        have hexp : t + (t - ℓ) = m + 1 := by omega
        have h1 := centralTrinomial_mod_prime_symmetry a b p ℓ hp hp2 hle2
        rw [hidx, hthalf] at h1
        rw [← ZMod.intCast_eq_intCast_iff] at h1
        push_cast at h1
        have h1' : T (m + 1) = D ^ (t - ℓ) * T ℓ := h1
        rw [h1', ← mul_assoc, ← pow_add, hexp]
      · have hle' : m + 1 ≤ t := by omega
        have hle2 : m + 1 ≤ (p - 1) / 2 := by omega
        have hidx : p - 1 - (m + 1) = ℓ := by omega
        have hexp : m + 1 + (t - (m + 1)) = t := by omega
        have h1 := centralTrinomial_mod_prime_symmetry a b p (m + 1) hp hp2 hle2
        rw [hidx, hthalf] at h1
        rw [← ZMod.intCast_eq_intCast_iff] at h1
        push_cast at h1
        have h1' : T ℓ = D ^ (t - (m + 1)) * T (m + 1) := h1
        rw [h1', ← mul_assoc, ← pow_add, hexp]
    have hsym2 : D ^ t * T m = D ^ m * T (ℓ + 1) := by
      by_cases hle : ℓ + 1 ≤ t
      · have hle2 : ℓ + 1 ≤ (p - 1) / 2 := by omega
        have hidx : p - 1 - (ℓ + 1) = m := by omega
        have hexp : t + (t - (ℓ + 1)) = m := by omega
        have h1 := centralTrinomial_mod_prime_symmetry a b p (ℓ + 1) hp hp2 hle2
        rw [hidx, hthalf] at h1
        rw [← ZMod.intCast_eq_intCast_iff] at h1
        push_cast at h1
        have h1' : T m = D ^ (t - (ℓ + 1)) * T (ℓ + 1) := h1
        rw [h1', ← mul_assoc, ← pow_add, hexp]
      · have hle' : m ≤ t := by omega
        have hle2 : m ≤ (p - 1) / 2 := by omega
        have hidx : p - 1 - m = ℓ + 1 := by omega
        have hexp : m + (t - m) = t := by omega
        have h1 := centralTrinomial_mod_prime_symmetry a b p m hp hp2 hle2
        rw [hidx, hthalf] at h1
        rw [← ZMod.intCast_eq_intCast_iff] at h1
        push_cast at h1
        have h1' : T (ℓ + 1) = D ^ (t - m) * T m := h1
        rw [h1', ← mul_assoc, ← pow_add, hexp]
    have hsym2' : D ^ t * D * T m = D ^ (m + 1) * T (ℓ + 1) := by
      rw [pow_succ]
      linear_combination D * hsym2
    linear_combination (D ^ t) * hcarry' + (T q * B) * hsym1 -
      (T q * T (p - 1) ^ (k + 1)) * hsym2'

end MetaMathlibExt
