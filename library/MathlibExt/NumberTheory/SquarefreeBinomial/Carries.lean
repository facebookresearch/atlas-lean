/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.PrimeFractionalParts
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The first three carries

Kummer's theorem bounds the number of carries at any three cuts by
one when the binomial coefficient is squarefree. On the prime block
the fractional parts then force an imbalance between the values at
`n` and `n-k`. For polynomially bounded rows this is impossible.
-/

public section

open Finset Filter

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma carry_cut (a b : ℕ) {q : ℕ} (hq : 0 < q) :
    Int.fract (a / (q : ℝ)) + Int.fract (b / (q : ℝ)) -
      Int.fract ((↑(a + b) : ℝ) / q) = if q ≤ a % q + b % q then 1 else 0 := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod, Int.fract_div_natCast_eq_div_natCast_mod,
    Int.fract_div_natCast_eq_div_natCast_mod, Nat.add_mod]
  split
  next h =>
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show a % q + b % q - q < q by
      have := Nat.mod_lt a hq
      have := Nat.mod_lt b hq
      omega), Nat.cast_sub h, Nat.cast_add]
    field_simp
    ring
  next h =>
    rw [Nat.mod_eq_of_lt (lt_of_not_ge h), Nat.cast_add, add_div, sub_self]

/-- If `k ≤ n` and `n.choose k` is squarefree, the sum of carries at the
first three cuts for any prime `p` is at most one, by `Nat.factorization_choose`. -/
theorem three_carries {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) (hs : Squarefree (n.choose k)) :
    cutSum p k + cutSum p (n - k) - cutSum p n ≤ 1 := by
  let s := fun b => (Ico 1 b).filter fun d => p ^ d ≤ k % p ^ d + (n - k) % p ^ d
  have h₁ : (s 4).card ≤ 1 := by
    have h := hs.natFactorization_le_one p
    rw [Nat.factorization_choose hp hk (by omega : Nat.log p n < Nat.log p n + 4)] at h
    exact (card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl
      (by omega : 4 ≤ Nat.log p n + 4)))).trans h
  have he : cutSum p k + cutSum p (n - k) - cutSum p n = (s 4).card := by
    rw [← mul_one (↑(s 4).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    unfold cutSum s
    rw [← sum_add_distrib, ← sum_sub_distrib,
      sum_filter]
    refine sum_congr rfl fun d _ => ?_
    have ht := carry_cut k (n - k) (q := p ^ d) (pow_pos hp.pos _)
    rw [Nat.add_sub_of_le hk, Nat.cast_pow] at ht
    exact ht
  rw [he]
  exact_mod_cast h₁

/-- For `k ≤ n` with squarefree binomial coefficient, suppose the first
three fractional parts for `k` sum to at least `1.47` times the number
of primes in `(P,2P]`. Then the sum for `n` exceeds the sum for `n-k`
by at least `0.4` times that number. -/
theorem cut_imbalance {P n k : ℕ} (hk : k ≤ n) (hs : Squarefree (n.choose k))
    (h : 147 / 100 * ((primeBlock P).card : ℝ) ≤ ∑ p ∈ primeBlock P, cutSum p k) :
    2 / 5 * ((primeBlock P).card : ℝ) ≤
      ∑ p ∈ primeBlock P, (cutSum p n - cutSum p (n - k)) := by
  have hh := sum_le_sum (s := primeBlock P) fun p hp =>
    three_carries (mem_filter.mp hp).2 hk hs
  rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  rw [sum_sub_distrib]
  linarith [Nat.cast_nonneg (α := ℝ) (primeBlock P).card]

private lemma scale_exists :
    ∀ᶠ k : ℕ in atTop, ∃ R : ℕ, 2 ≤ R ∧ R ^ 256 ≤ k ∧ k ≤ R ^ 257 ∧
      R ^ 56 ≤ (primeBlock (R ^ 64)).card ∧
      ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
        147 / 100 * ((primeBlock (R ^ 64)).card : ℝ) ≤
          ∑ p ∈ primeBlock (R ^ 64), cutSum p v ∧
        ∑ p ∈ primeBlock (R ^ 64), cutSum p v ≤
          153 / 100 * ((primeBlock (R ^ 64)).card : ℝ) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2 ^ 256 : ℕ)).and (primeBlock_card.and cutSum_bounds))
  filter_upwards [eventually_ge_atTop (r ^ 256), eventually_ge_atTop r] with k hk hk'
  let R := Nat.findGreatest (fun j => j ^ 256 ≤ k) k
  have hR : r ≤ R := Nat.le_findGreatest hk' hk
  obtain ⟨ht, h⟩ := hr R hR
  have hr₂ : 2 ≤ R := (Nat.le_self_pow (by decide : 256 ≠ 0) 2).trans ht
  refine ⟨R, hr₂,
    Nat.findGreatest_spec (P := fun j => j ^ 256 ≤ k) hk' hk, ?_, h⟩
  have hu : k < (R + 1) ^ 256 := by
    by_contra! hh
    have he := (Nat.le_self_pow (by decide : 256 ≠ 0) (R + 1)).trans hh
    exact Nat.findGreatest_is_greatest (P := fun j => j ^ 256 ≤ k) (Nat.lt_succ_self R) he hh
  calc
    _ ≤ (R + 1) ^ 256 := hu.le
    _ ≤ (2 * R) ^ 256 := Nat.pow_le_pow_left (by omega) _
    _ ≤ R ^ 257 := by rw [mul_pow, pow_succ' R 256]; exact Nat.mul_le_mul_right _ ht

/-- For every sufficiently large column `k` there is a natural `R ≥ 2`
with `R^256 ≤ k ≤ R^257`, at least `R^56` primes in `(R^64,2R^64]`,
and a lower bound of `1.47` on the mean of `cutSum p k` there. For any
`n ≥ 2k` with `n.choose k` squarefree one necessarily has `k^16 < n`. -/
theorem column_scale :
    ∀ᶠ k : ℕ in atTop, ∃ R : ℕ, 2 ≤ R ∧ R ^ 256 ≤ k ∧ k ≤ R ^ 257 ∧
      R ^ 56 ≤ (primeBlock (R ^ 64)).card ∧
      147 / 100 * ((primeBlock (R ^ 64)).card : ℝ) ≤ ∑ p ∈ primeBlock (R ^ 64), cutSum p k ∧
      ∀ n : ℕ, 2 * k ≤ n → Squarefree (n.choose k) → k ^ 16 < n := by
  filter_upwards [scale_exists] with k h
  obtain ⟨R, hr, hlo, hup, hc, he⟩ := h
  have hh : k ^ 16 ≤ (R ^ 64) ^ 70 := by
    refine (Nat.pow_le_pow_left hup _).trans ?_
    rw [← pow_mul, ← pow_mul]
    have hm : Monotone (fun t : ℕ => R ^ t) := fun _ _ h =>
      Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hr) h
    exact hm (by decide : 257 * 16 ≤ 64 * 70)
  have hl : (R ^ 64) ^ 4 ≤ k := by rw [← pow_mul]; exact hlo
  have hk := (he k hl ((Nat.le_self_pow (by decide : 16 ≠ 0) k).trans hh)).1
  refine ⟨R, hr, hlo, hup, hc, hk, ?_⟩
  intro n hn hs
  by_contra! hu
  have hi := cut_imbalance (by omega : k ≤ n) hs hk
  rw [sum_sub_distrib] at hi
  have hp : 0 < ((primeBlock (R ^ 64)).card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < R ^ 56) hc
  linarith [(he n (by omega) (hu.trans hh)).2, (he (n - k) (by omega) (by omega)).1]

end MathlibExt.NumberTheory.SquarefreeBinomial
