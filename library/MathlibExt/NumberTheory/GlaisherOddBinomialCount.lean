/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Glaisher's count of odd binomial coefficients

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §1, manuscript p. 4.
-/

namespace Nat
open Finset

private abbrev oddRow (n : ℕ) := (range (n + 1)).filter (fun k => Odd (n.choose k))

/-- **Odd binomial coefficients and the last binary digit.** For natural numbers $n$ and $k$,
the binomial coefficient $\binom nk$ is odd if and only if $k \bmod 2 \le n \bmod 2$ and
$\binom{\lfloor n/2\rfloor}{\lfloor k/2\rfloor}$ is odd. This is Lucas's theorem at the prime $2$
for the last binary digit; it is derived here from Mathlib's
`Choose.choose_modEq_choose_mod_mul_choose_div_nat`. -/
public theorem odd_digit_step (n k : ℕ) :
    Odd (n.choose k) ↔ k % 2 ≤ n % 2 ∧ Odd ((n / 2).choose (k / 2)) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := k)
  change n.choose k % 2 = _ at h
  rw [Nat.odd_iff, h, ← Nat.odd_iff, Nat.odd_mul]
  have hn : n % 2 ≤ 1 := by omega
  have hk : k % 2 ≤ 1 := by omega
  interval_cases n % 2 <;> interval_cases k % 2 <;> simp

private lemma oddRow_card_step (n : ℕ) : #(oddRow n) = #(oddRow (n / 2)) * (n % 2 + 1) := by
  rw [← card_range (n % 2 + 1), ← card_product]
  apply card_bij (fun k _ => (k / 2, k % 2))
  · intro k hk
    obtain ⟨hle, ho⟩ := mem_filter.mp hk
    have hc := (odd_digit_step _ _).mp ho
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range_succ_iff.mpr
      (Nat.div_le_div_right (mem_range_succ_iff.mp hle)), hc.2⟩, mem_range_succ_iff.mpr hc.1⟩
  · intro k _ l _ he
    have := congrArg Prod.fst he
    have := congrArg Prod.snd he
    simp only at *
    omega
  · rintro ⟨q, r⟩ h
    obtain ⟨hq, hr⟩ := mem_product.mp h
    obtain ⟨hle, hodd⟩ := mem_filter.mp hq
    have hq' := mem_range_succ_iff.mp hle
    have hr' := mem_range_succ_iff.mp hr
    have hdiv : (2*q+r) / 2 = q := by omega
    have hmod : (2*q+r) % 2 = r := by omega
    exact ⟨2*q+r, mem_filter.mpr ⟨mem_range.mpr (by omega),
      (odd_digit_step _ _).mpr (by simpa only [hdiv, hmod] using And.intro hr' hodd)⟩,
      Prod.ext hdiv hmod⟩

/-- **Glaisher's count of odd entries in a row of Pascal's triangle.** If the binary expansion
of $n\ge0$ has $k$ ones, there are exactly $2^k$ odd binomial coefficients $\binom nj$ with
$0\le j\le n$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §1, p. 4, discussion preceding (10). -/
public theorem card_odd_choose (n : ℕ) :
    #((range (n+1)).filter fun k => Odd (n.choose k)) = 2 ^ (digits 2 n).count 1 := by
  change #(oddRow n) = 2 ^ (digits 2 n).count 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    rw [oddRow_card_step, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)),
      digits_of_two_le_of_pos (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero hn)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, pow_succ]

end Nat
