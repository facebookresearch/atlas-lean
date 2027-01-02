/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MedianGenocchiNumber
import MathlibExt.Combinatorics.Enumerative.EulerSeidelMatrix
import MathlibExt.NumberTheory.GenocchiBernoulli
import MathlibExt.RingTheory.PowerSeries.BinomialProduct
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Divisibility of median Genocchi numbers

This file proves Chen's power-of-two divisibility and modulo-six congruence for
the odd-indexed median Genocchi numbers. It connects their Bernoulli definition
to a finite Euler-Seidel and Legendre-Stirling table, then normalizes that table
over the integers.
-/

namespace MetaMathlibExt

@[expose]
public section

private theorem mgen_genocchi_eq_mk : genocchiPowerSeries =
    PowerSeries.mk fun k => genocchiNumberViaBernoulli k / (k.factorial : ℚ) := by
  ext n
  rw [PowerSeries.coeff_mk, genocchiNumberViaBernoulli_eq_genocchiNumber,
    genocchiNumber_eq]
  have hfact : ((n.factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private theorem mgen_genocchi_mul_exp :
    genocchiPowerSeries * PowerSeries.exp ℚ = 2 * PowerSeries.X - genocchiPowerSeries := by
  have hG : genocchiPowerSeries * (PowerSeries.exp ℚ + 1) = 2 * PowerSeries.X := by
    rw [genocchiPowerSeries_eq, mul_assoc, PowerSeries.inv_mul_cancel]
    · ring
    · simp [map_add, PowerSeries.constantCoeff_exp]
  calc
    genocchiPowerSeries * PowerSeries.exp ℚ
        = genocchiPowerSeries * (PowerSeries.exp ℚ + 1) - genocchiPowerSeries := by ring
    _ = 2 * PowerSeries.X - genocchiPowerSeries := by rw [hG]

private theorem mgen_genocchi_reflection_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
      genocchiNumberViaBernoulli k) =
      (-1 : ℚ) ^ (n + 1) * genocchiNumberViaBernoulli n := by
  have hcoeff := congrArg (PowerSeries.coeff n) mgen_genocchi_mul_exp
  rw [mgen_genocchi_eq_mk, exp_rat_eq_mk,
    coeff_mul_egf (fun k => genocchiNumberViaBernoulli k) (fun _ => 1) n] at hcoeff
  rw [map_sub] at hcoeff
  simp only [mul_one, PowerSeries.coeff_mk] at hcoeff
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat _ _).symm
  rw [h2, PowerSeries.coeff_C_mul] at hcoeff
  simp only [PowerSeries.coeff_X] at hcoeff
  have hfact : ((n.factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  by_cases hn1 : n = 1
  · subst n
    have hg1 : genocchiNumberViaBernoulli 1 = 1 := by
      norm_num [genocchiNumberViaBernoulli, bernoulli_one]
    rw [hg1] at hcoeff ⊢
    norm_num at hcoeff ⊢
    exact hcoeff
  · simp only [hn1, ite_false, mul_zero, zero_sub] at hcoeff
    have hsum := congrArg (· * (n.factorial : ℚ)) hcoeff
    rw [div_mul_cancel₀ _ hfact, neg_mul, div_mul_cancel₀ _ hfact] at hsum
    rcases n.even_or_odd with hnEven | hnOdd
    · rw [pow_succ, Even.neg_one_pow hnEven]
      norm_num
      exact hsum
    · obtain ⟨r, hr⟩ := hnOdd
      have hnlt : 1 < n := by omega
      have hg : genocchiNumberViaBernoulli n = 0 := by
        rw [genocchiNumberViaBernoulli,
          bernoulli_eq_zero_of_odd (⟨r, hr⟩ : Odd n) hnlt, mul_zero]
      simpa [hg] using hsum

private theorem mgen_seidel_antisymm (a : ℕ → ℚ)
    (h : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * a i =
      (-1 : ℚ) ^ (m + 1) * a m) (n k : ℕ) :
    eulerSeidelMatrix a n k =
      (-1 : ℚ) ^ (n + k + 1) * eulerSeidelMatrix a k n := by
  induction k generalizing n with
  | zero =>
      have h0 : eulerSeidelMatrix a n 0 = a n := rfl
      have hSn : eulerSeidelMatrix a 0 n =
          ∑ i ∈ Finset.range (n + 1), n.choose i • a (0 + i) :=
        eulerSeidelMatrix_eq_sum a 0 n
      have hsum : (∑ i ∈ Finset.range (n + 1), n.choose i • a (0 + i)) =
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * a i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [nsmul_eq_mul, zero_add]
      have hneg : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨n + 1, rfl⟩
      rw [h0, hSn, hsum, h n, show n + 0 + 1 = n + 1 by omega, ← mul_assoc,
        hneg, one_mul]
  | succ k ih =>
      have hdef : eulerSeidelMatrix a n (k + 1) =
          eulerSeidelMatrix a n k + eulerSeidelMatrix a (n + 1) k := rfl
      have hdef2 : eulerSeidelMatrix a k (n + 1) =
          eulerSeidelMatrix a k n + eulerSeidelMatrix a (k + 1) n := rfl
      rw [hdef, ih n, ih (n + 1),
        show (n + 1) + k + 1 = (n + k + 1) + 1 by omega,
        show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, pow_succ, pow_succ]
      linear_combination (-(-1 : ℚ) ^ (n + k + 1)) * hdef2

private theorem mgen_genocchi_seidel_antisymm (n k : ℕ) :
    eulerSeidelMatrix genocchiNumberViaBernoulli n k =
      (-1 : ℚ) ^ (n + k + 1) *
        eulerSeidelMatrix genocchiNumberViaBernoulli k n :=
  mgen_seidel_antisymm genocchiNumberViaBernoulli mgen_genocchi_reflection_sum n k

private def mgenTransform (a : ℕ → ℚ) (c : ℚ) (m : ℕ) : ℚ :=
  a (m + 2) + a (m + 1) - c * a m

private theorem mgen_seidel_transform (a : ℕ → ℚ) (c : ℚ) (n k : ℕ) :
    eulerSeidelMatrix (mgenTransform a c) n k =
      eulerSeidelMatrix a (n + 1) (k + 1) - c * eulerSeidelMatrix a n k := by
  induction k generalizing n with
  | zero =>
      change a (n + 2) + a (n + 1) - c * a n =
        (a (n + 1) + a (n + 1 + 1)) - c * a n
      rw [show n + 1 + 1 = n + 2 by omega]
      ring
  | succ k ih =>
      change eulerSeidelMatrix (mgenTransform a c) n k +
          eulerSeidelMatrix (mgenTransform a c) (n + 1) k = _
      rw [ih n, ih (n + 1)]
      change (eulerSeidelMatrix a (n + 1) (k + 1) - c * eulerSeidelMatrix a n k) +
          (eulerSeidelMatrix a (n + 1 + 1) (k + 1) -
            c * eulerSeidelMatrix a (n + 1) k) =
        (eulerSeidelMatrix a (n + 1) (k + 1) +
            eulerSeidelMatrix a (n + 1 + 1) (k + 1)) -
          c * (eulerSeidelMatrix a n k + eulerSeidelMatrix a (n + 1) k)
      ring

private theorem mgen_transform_antisymm (a : ℕ → ℚ) (c : ℚ)
    (h : ∀ n k : ℕ, eulerSeidelMatrix a n k =
      (-1 : ℚ) ^ (n + k + 1) * eulerSeidelMatrix a k n) (n k : ℕ) :
    eulerSeidelMatrix (mgenTransform a c) n k =
      (-1 : ℚ) ^ (n + k + 1) *
        eulerSeidelMatrix (mgenTransform a c) k n := by
  rw [mgen_seidel_transform, mgen_seidel_transform, h (n + 1) (k + 1), h n k]
  have hpow : (-1 : ℚ) ^ (n + 1 + (k + 1) + 1) =
      (-1 : ℚ) ^ (n + k + 1) := by
    rw [show n + 1 + (k + 1) + 1 = (n + k + 1) + 2 by omega, pow_add]
    norm_num
  rw [hpow]
  ring

private def mgenBasisSeq : ℕ → ℕ → ℚ
  | 0 => genocchiNumberViaBernoulli
  | k + 1 => mgenTransform (mgenBasisSeq k) ((k : ℚ) * (k + 1))

private theorem mgenBasisSeq_antisymm : ∀ k n m : ℕ,
    eulerSeidelMatrix (mgenBasisSeq k) n m =
      (-1 : ℚ) ^ (n + m + 1) * eulerSeidelMatrix (mgenBasisSeq k) m n := by
  intro k
  induction k with
  | zero => exact mgen_genocchi_seidel_antisymm
  | succ k ih =>
      exact mgen_transform_antisymm _ _ ih

private theorem mgenBasisSeq_pair : ∀ k r : ℕ, 1 ≤ r →
    mgenBasisSeq k (2 * r + 1) = (k : ℚ) * mgenBasisSeq k (2 * r) := by
  intro k
  induction k with
  | zero =>
      intro r hr
      have hodd : Odd (2 * r + 1) := ⟨r, by omega⟩
      have hlt : 1 < 2 * r + 1 := by omega
      simp only [mgenBasisSeq, Nat.cast_zero, zero_mul]
      rw [genocchiNumberViaBernoulli, bernoulli_eq_zero_of_odd hodd hlt, mul_zero]
  | succ k ih =>
      intro r hr
      rw [mgenBasisSeq, mgenTransform, mgenTransform,
        show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
        show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        ih (r + 1) (by omega), ih r hr]
      push_cast
      ring

private theorem mgenBasisSeq_two (k : ℕ) :
    mgenBasisSeq k 2 = -mgenBasisSeq k 1 := by
  have h00 := mgenBasisSeq_antisymm k 0 0
  have hb0 : mgenBasisSeq k 0 = 0 := by
    norm_num [eulerSeidelMatrix] at h00
    linarith
  have h20 := mgenBasisSeq_antisymm k 2 0
  norm_num [eulerSeidelMatrix, hb0] at h20
  linarith

private theorem mgenBasisSeq_one : ∀ k : ℕ,
    mgenBasisSeq k 1 = (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 := by
  intro k
  induction k with
  | zero =>
      norm_num [mgenBasisSeq, genocchiNumberViaBernoulli, bernoulli_one]
  | succ k ih =>
      rw [mgenBasisSeq, mgenTransform, mgenBasisSeq_pair k 1 (by omega),
        mgenBasisSeq_two k, ih, pow_succ, Nat.factorial_succ]
      push_cast
      ring

private def mgenLS : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => mgenLS n k + (k + 1) * (k + 2) * mgenLS n (k + 1)

private theorem mgenLS_eq_zero_of_lt : ∀ n k : ℕ, n < k → mgenLS n k = 0 := by
  intro n
  induction n with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [mgenLS, ih k (by omega), ih (k + 1) (by omega)]
          simp

private theorem mgenLS_sum_succ (n : ℕ) (b : ℕ → ℚ) :
    (∑ k ∈ Finset.range (n + 1), (mgenLS n k : ℚ) *
      (b (k + 1) + (k : ℚ) * (k + 1) * b k)) =
      ∑ k ∈ Finset.range (n + 2), (mgenLS (n + 1) k : ℚ) * b k := by
  let g : ℕ → ℚ := fun k => mgenLS n k * (k * (k + 1) * b k)
  have hg : ∑ k ∈ Finset.range (n + 1), (g (k + 1) - g k) = 0 :=
    (Finset.sum_range_sub g _).trans (by simp [g, mgenLS_eq_zero_of_lt])
  rw [Finset.sum_range_succ' _ (n + 1), ← add_zero (Finset.sum _ _), ← hg,
    ← Finset.sum_add_distrib]
  simp only [mgenLS, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast [g]
  ring

private def mgenLIter : ℕ → ℕ → ℚ
  | 0 => genocchiNumberViaBernoulli
  | n + 1 => mgenTransform (mgenLIter n) 0

private theorem mgenBasisSeq_shift (k m : ℕ) :
    mgenBasisSeq k (m + 2) + mgenBasisSeq k (m + 1) =
      mgenBasisSeq (k + 1) m + (k : ℚ) * (k + 1) * mgenBasisSeq k m := by
  rw [mgenBasisSeq, mgenTransform]
  ring

private theorem mgenLIter_eq_sum : ∀ n m : ℕ,
    mgenLIter n m = ∑ k ∈ Finset.range (n + 1),
      (mgenLS n k : ℚ) * mgenBasisSeq k m := by
  intro n
  induction n with
  | zero =>
      intro m
      simp [mgenLIter, mgenLS, mgenBasisSeq]
  | succ n ih =>
      intro m
      rw [mgenLIter, mgenTransform, ih (m + 2), ih (m + 1)]
      simp only [zero_mul, sub_zero]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ k ∈ Finset.range (n + 1),
            ((mgenLS n k : ℚ) * mgenBasisSeq k (m + 2) +
              (mgenLS n k : ℚ) * mgenBasisSeq k (m + 1))) =
            ∑ k ∈ Finset.range (n + 1), (mgenLS n k : ℚ) *
              (mgenBasisSeq (k + 1) m +
                (k : ℚ) * (k + 1) * mgenBasisSeq k m) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [← mul_add, mgenBasisSeq_shift]
        _ = _ := mgenLS_sum_succ n (fun k => mgenBasisSeq k m)

private theorem mgenLIter_eq_seidel : ∀ n m : ℕ,
    mgenLIter n m = eulerSeidelMatrix genocchiNumberViaBernoulli (m + n) n := by
  intro n
  induction n with
  | zero =>
      intro m
      rfl
  | succ n ih =>
      intro m
      rw [mgenLIter, mgenTransform, ih (m + 2), ih (m + 1)]
      simp only [zero_mul, sub_zero]
      rw [show m + 2 + n = m + (n + 1) + 1 by omega,
        show m + 1 + n = m + (n + 1) by omega]
      change _ + _ = _ + _
      ac_rfl

private theorem mgen_median_eq_full (m : ℕ) (hm : 1 ≤ m) :
    medianGenocchiOdd m = ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℚ) * genocchiNumberViaBernoulli (m + 1 + i) := by
  rw [medianGenocchiOdd, ite_eq_right (by omega : m ≠ 0)]
  refine Finset.sum_of_injOn (fun k => m - (2 * k + 1)) ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb hab
    omega
  · intro k _
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro i hi himage
    have hodd : Odd (m + 1 + i) := by
      by_contra heven
      rw [Nat.not_odd_iff] at heven
      rw [Finset.mem_range] at hi
      refine himage ⟨(m - i) / 2, ?_, ?_⟩
      · simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · dsimp only
        omega
    rw [genocchiNumberViaBernoulli, bernoulli_eq_zero_of_odd hodd (by omega), mul_zero, mul_zero]
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_symm (by omega), show m + 1 + (m - (2 * k + 1)) = 2 * m - 2 * k by omega]

private theorem mgen_median_eq_LIter (m : ℕ) (hm : 1 ≤ m) :
    medianGenocchiOdd m = mgenLIter m 1 := by
  rw [mgen_median_eq_full m hm, mgenLIter_eq_seidel,
    eulerSeidelMatrix_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [nsmul_eq_mul]
  rw [show 1 + m + i = m + 1 + i by omega]

private theorem mgen_median_eq_basis (m : ℕ) (hm : 1 ≤ m) :
    medianGenocchiOdd m = ∑ k ∈ Finset.range (m + 1),
      (mgenLS m k : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2) := by
  rw [mgen_median_eq_LIter m hm, mgenLIter_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mgenBasisSeq_one]

private theorem mgen_basis_row_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2),
      (mgenLS (n + 1) k : ℚ) * ((-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2)) =
      -∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (mgenLS n k : ℚ) *
          (k.factorial : ℚ) * ((k + 1).factorial : ℚ) := by
  rw [← mgenLS_sum_succ n (fun k => (-1 : ℚ) ^ k * (k.factorial : ℚ) ^ 2),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  ring

private def mgenNormalizedLS : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      mgenNormalizedLS n k + ((k + 1) * (k + 2) / 2) * mgenNormalizedLS n (k + 1)

/-- For all natural numbers `n` and `k`, `2 ^ k` times the Legendre–Stirling number `mgenLS n k`
is `2 ^ n` times its normalization `mgenNormalizedLS n k`. -/
private theorem mgen_two_pow_mul_LS : ∀ n k : ℕ,
    2 ^ k * mgenLS n k = 2 ^ n * mgenNormalizedLS n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
      obtain ⟨t, ht⟩ : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      rw [mgenLS, mgenNormalizedLS, ht, Nat.mul_div_cancel_left t two_pos]
      calc
        _ = 2 * (2 ^ k * mgenLS n k) + 2 * t * (2 ^ (k + 1) * mgenLS n (k + 1)) := by ring
        _ = _ := by rw [mgen_two_pow_mul_LS n k, mgen_two_pow_mul_LS n (k + 1)]; ring

private def mgenFactor : ℕ → ℕ
  | 0 => 1
  | k + 1 => mgenFactor k * ((k + 1) * (k + 2) / 2)

private theorem mgen_factorial_mul_factorial (k : ℕ) :
    k.factorial * (k + 1).factorial = 2 ^ k * mgenFactor k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      obtain ⟨t, ht⟩ : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      rw [mgenFactor, ht, Nat.mul_div_cancel_left t two_pos]
      calc
        _ = (k.factorial * (k + 1).factorial) * ((k + 1) * (k + 2)) := by
          rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ring
        _ = _ := by rw [ih, ht]; ring

/-- For a natural number `n`, the integer
`-∑ k ∈ range (n + 1), (-1) ^ k * mgenNormalizedLS n k * mgenFactor k`. By
`mgen_median_eq_pow_mul_quotient` it is the median Genocchi number `H_{2n+3}` divided by `2 ^ n`. -/
private def mgenQuotient (n : ℕ) : ℤ :=
  -∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (mgenNormalizedLS n k : ℤ) * (mgenFactor k : ℤ)

/-- For every natural number `n`, the median Genocchi number `H_{2n+3}` is `2 ^ n` times the
integer `mgenQuotient n`. -/
private theorem mgen_median_eq_pow_mul_quotient (n : ℕ) :
    medianGenocchiOdd (n + 1) = (2 : ℚ) ^ n * mgenQuotient n := by
  rw [mgen_median_eq_basis (n + 1) (by omega), mgen_basis_row_succ, mgenQuotient]
  push_cast
  rw [mul_neg, Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  have hls : (2 : ℚ) ^ k * mgenLS n k = 2 ^ n * mgenNormalizedLS n k :=
    mod_cast mgen_two_pow_mul_LS n k
  have hfact : (k.factorial : ℚ) * (k + 1).factorial = 2 ^ k * mgenFactor k :=
    mod_cast mgen_factorial_mul_factorial k
  linear_combination (-1 : ℚ) ^ k * mgenLS n k * hfact + (-1 : ℚ) ^ k * mgenFactor k * hls

/-- For every natural number `k`, six divides `mgenFactor (k + 3)`. -/
private theorem mgen_six_dvd_factor_add_three (k : ℕ) : 6 ∣ mgenFactor (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih => exact dvd_mul_of_dvd_left ih _

private theorem mgenNormalizedLS_one (n : ℕ) :
    mgenNormalizedLS (n + 1) 1 = 1 := by
  induction n with
  | zero => norm_num [mgenNormalizedLS]
  | succ n ih => rw [mgenNormalizedLS, ih]; rfl

private theorem mgenNormalizedLS_two_mod_two (n : ℕ) :
    mgenNormalizedLS (n + 1) 2 % 2 = n % 2 := by
  induction n with
  | zero => norm_num [mgenNormalizedLS]
  | succ n ih =>
      rw [mgenNormalizedLS, mgenNormalizedLS_one]
      change (1 + 3 * mgenNormalizedLS (n + 1) 2) % 2 = (n + 1) % 2
      omega

/-- For every natural number `n` with `1 ≤ n`, the integer `mgenQuotient n` is congruent modulo
six to `1` if `n` is odd and to `4` if `n` is even. -/
private theorem mgenQuotient_mod_six (n : ℕ) (hn : 1 ≤ n) :
    mgenQuotient n ≡ if Odd n then 1 else 4 [ZMOD 6] := by
  obtain _ | _ | m := n
  · omega
  · decide
  · obtain ⟨c, hc⟩ : (6 : ℤ) ∣ ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k + 3) *
        (mgenNormalizedLS (m + 2) (k + 3) : ℤ) * (mgenFactor (k + 3) : ℤ) :=
      Finset.dvd_sum fun k _ =>
        dvd_mul_of_dvd_right (mod_cast mgen_six_dvd_factor_add_three k) _
    have hzero : mgenNormalizedLS (m + 2) 0 = 0 := rfl
    have htwo : mgenNormalizedLS (m + 2) 2 % 2 = (m + 1) % 2 := mgenNormalizedLS_two_mod_two (m + 1)
    have hquot : mgenQuotient (m + 2) = 1 - 3 * mgenNormalizedLS (m + 2) 2 - 6 * c := by
      rw [mgenQuotient, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', hc]
      simp [hzero, mgenNormalizedLS_one, mgenFactor]
      ring
    rw [hquot, Int.ModEq]
    simp only [Nat.odd_iff]
    split_ifs <;> omega

/-- **Divisibility of the median Genocchi numbers.** Let $H_{2m+1}$ denote the odd-indexed median
Genocchi values, with the signs given by their defining sum, so that $H_5 = 2$, $H_7 = -8$ and
$H_9 = 56$. For every natural number $n \ge 1$ there is an integer $z$ with $H_{2n+3} = 2^n z$,
and $z \equiv 1 \pmod 6$ if $n$ is odd, while $z \equiv 4 \pmod 6$ if $n$ is even.

Proof: The antisymmetry of the Euler–Seidel matrix of the Genocchi numbers writes $H_{2n+3}$ as
an alternating sum of Legendre–Stirling numbers times $k!\,(k+1)!$. Pulling a power of two out of
each term gives the factor $2^n$; in the remaining sum every term from the fourth on is divisible
by $6$, which gives the residue. The divisibility and residue arguments are Chen's, applied to
this finite sum instead of his continued fraction.

Source: Kwang-Wu Chen, *An Interesting Lemma for Regular C-fractions*, Journal of Integer
Sequences 6 (2003), Article 03.4.8: <https://cs.uwaterloo.ca/journals/JIS/VOL6/Chen/chen50.tex>.
Proves `Wanted` entry `medianGenocchiOdd_divisibility`.
-/
theorem medianGenocchiOdd_divisibility (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, medianGenocchiOdd (n + 1) = (2 : ℚ) ^ n * z ∧
      Int.ModEq 6 z (if Odd n then 1 else 4) :=
  ⟨mgenQuotient n, mgen_median_eq_pow_mul_quotient n, mgenQuotient_mod_six n hn⟩

end

end MetaMathlibExt
