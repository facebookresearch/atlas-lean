/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MetaMathlibExt

/-! # Signed tangent number 2-adic divisibility and mod-6 congruence
-/

/-- For `i < n`, halving the binomial coefficient `C(2n, 2i+1)` in `ℤ` is exact:
`2 * (C(2n, 2i+1) / 2) = C(2n, 2i+1)`. -/
private lemma two_mul_choose_odd_div_two_aux (n i : ℕ) (hi : i < n) :
    2 * ((((2 * n).choose (2 * i + 1) : ℕ) : ℤ) / 2)
      = (((2 * n).choose (2 * i + 1) : ℕ) : ℤ) := by
  have hC : 2 ∣ (2 * n).choose (2 * i + 1) := by
    apply (Nat.coprime_two_left.mpr (odd_two_mul_add_one i)).dvd_of_dvd_mul_right
    rw [Nat.choose_succ_right_eq]
    apply dvd_mul_of_dvd_right
    rw [← even_iff_two_dvd, Nat.even_sub (by omega)]
    simp
  exact Int.mul_ediv_cancel' (by exact_mod_cast hC)

/-- Factorisation of an odd-index term of the recurrence sum: for `i < n`, if
`2 ^ i ∣ T (2i+1)` and `2 ^ (n-1-i) ∣ T (2(n-1-i)+1)`, then
`C(2n, 2i+1) * T (2i+1) * T (2n - (2i+1))` equals `2 ^ n` times
`(C(2n, 2i+1) / 2) * (T (2i+1) / 2 ^ i) * (T (2(n-1-i)+1) / 2 ^ (n-1-i))`. -/
private lemma odd_term_factorisation_aux (T : ℕ → ℤ) (n i : ℕ) (hi : i < n)
    (h1 : (2 : ℤ) ^ i ∣ T (2 * i + 1))
    (h2 : (2 : ℤ) ^ (n - 1 - i) ∣ T (2 * (n - 1 - i) + 1)) :
    (((2 * n).choose (2 * i + 1) : ℕ) : ℤ) * T (2 * i + 1) * T (2 * n - (2 * i + 1))
      = (2 : ℤ) ^ n *
        (((((2 * n).choose (2 * i + 1) : ℕ) : ℤ) / 2)
          * (T (2 * i + 1) / (2 : ℤ) ^ i)
          * (T (2 * (n - 1 - i) + 1) / (2 : ℤ) ^ (n - 1 - i))) := by
  have hco : 2 * n - (2 * i + 1) = 2 * (n - 1 - i) + 1 := by omega
  have hpow : (2 : ℤ) ^ n = 2 * 2 ^ i * 2 ^ (n - 1 - i) := by
    rw [← pow_succ', ← pow_add, show i + 1 + (n - 1 - i) = n by omega]
  rw [hco, hpow, mul_mul_mul_comm, mul_mul_mul_comm (2 : ℤ) (2 ^ i),
    two_mul_choose_odd_div_two_aux n i hi, Int.mul_ediv_cancel' h1, Int.mul_ediv_cancel' h2]

private lemma filter_odd_image_aux (n : ℕ) :
    Finset.filter Odd (Finset.range (2 * n + 1))
      = Finset.image (fun i => 2 * i + 1) (Finset.range n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hk, i, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by omega, i, rfl⟩

private lemma odd_sum_aux (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.filter Odd (Finset.range (2 * n + 1)), (2 * n).choose k
      = 2 ^ (2 * n - 1) := by
  have hne : 2 * n ≠ 0 := by omega
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [mul_pow_sub_one hne, ← Nat.sum_range_choose]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  -- Subtracting the alternating sum cancels the even terms and doubles the odd ones.
  rw [← sub_zero (∑ k ∈ Finset.range (2 * n + 1), ((2 * n).choose k : ℤ)),
    ← Int.alternating_sum_range_choose_of_ne hne, ← Finset.sum_sub_distrib,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : Odd k
  · rw [ite_eq_left hk, hk.neg_one_pow, neg_one_mul, sub_neg_eq_add, two_mul]
  · rw [ite_eq_right hk, (Nat.not_odd_iff_even.mp hk).neg_one_pow, one_mul, sub_self, mul_zero]

private lemma Csum_aux (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (2 * n).choose (2 * i + 1) = 2 ^ (2 * n - 1) := by
  have h := odd_sum_aux n hn
  rwa [filter_odd_image_aux, Finset.sum_image (by simp [Set.InjOn])] at h

section

variable (T : ℕ → ℤ) (hT_zero : T 0 = 0)
    (hT_succ : ∀ m : ℕ, T (m + 1) =
      (if m = 0 then 1 else 0) -
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * T k * T (m - k))
include hT_zero hT_succ

private lemma T_one_aux : T 1 = 1 := by
  simpa [hT_zero] using hT_succ 0

private lemma T_even_aux (N : ℕ) (hN : Even N) : T N = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    cases N with
    | zero => exact hT_zero
    | succ m =>
      have hm := Nat.even_add_one.mp hN
      have hm0 : m ≠ 0 := by rintro rfl; exact hm Even.zero
      rw [hT_succ, ite_eq_right hm0, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases he : Even k
      · rw [ih k hk he, mul_zero, zero_mul]
      · have hmk := (Nat.even_sub (Nat.le_of_lt_succ hk)).mpr (iff_of_false hm he)
        rw [ih (m - k) (by omega) hmk, mul_zero]

private lemma dvd_aux (n : ℕ) : (2 : ℤ) ^ n ∣ T (2 * n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [hT_succ, ite_eq_right (by omega), zero_sub]
    refine dvd_neg.mpr (Finset.dvd_sum fun k hk => ?_)
    rw [Finset.mem_range] at hk
    by_cases hke : Even k
    · simp [T_even_aux T hT_zero hT_succ k hke]
    obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp hke
    have hin : i < n := by omega
    rw [odd_term_factorisation_aux T n i hin (ih i hin) (ih (n - 1 - i) (by omega))]
    exact dvd_mul_right _ _

private lemma U_rec_aux (n : ℕ) (hn : 1 ≤ n) :
    T (2 * n + 1) / (2 : ℤ) ^ n =
      - ∑ i ∈ Finset.range n,
        ((((2 * n).choose (2 * i + 1) : ℕ) : ℤ) / 2)
          * (T (2 * i + 1) / (2 : ℤ) ^ i)
          * (T (2 * (n - 1 - i) + 1) / (2 : ℤ) ^ (n - 1 - i)) := by
  apply Int.ediv_eq_of_eq_mul_right (pow_ne_zero _ (by decide))
  rw [hT_succ, ite_eq_right (by omega), zero_sub, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := Odd), filter_odd_image_aux,
    Finset.sum_image (by simp [Set.InjOn])]
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact odd_term_factorisation_aux T n i (Finset.mem_range.mp hi)
      (dvd_aux T hT_zero hT_succ i) (dvd_aux T hT_zero hT_succ (n - 1 - i))
  · intro k _ h
    apply Nat.not_even_iff_odd.mp
    intro he
    simp [T_even_aux T hT_zero hT_succ k he] at h

private lemma T_three_aux : T 3 = -2 := by
  have hT1 := T_one_aux T hT_zero hT_succ
  have hT2 := T_even_aux T hT_zero hT_succ 2 ⟨1, rfl⟩
  rw [hT_succ 2]
  simp [Finset.sum_range_succ, Nat.choose, hT_zero, hT1, hT2]

private lemma T_five_aux : T 5 = 16 := by
  have hT1 := T_one_aux T hT_zero hT_succ
  have hT2 := T_even_aux T hT_zero hT_succ 2 ⟨1, rfl⟩
  have hT3 := T_three_aux T hT_zero hT_succ
  have hT4 := T_even_aux T hT_zero hT_succ 4 ⟨2, rfl⟩
  rw [hT_succ 4]
  simp [Finset.sum_range_succ, Nat.choose, hT_zero, hT1, hT2, hT3, hT4]

private lemma T_seven_aux : T 7 = -272 := by
  have hT1 := T_one_aux T hT_zero hT_succ
  have hT2 := T_even_aux T hT_zero hT_succ 2 ⟨1, rfl⟩
  have hT3 := T_three_aux T hT_zero hT_succ
  have hT4 := T_even_aux T hT_zero hT_succ 4 ⟨2, rfl⟩
  have hT5 := T_five_aux T hT_zero hT_succ
  have hT6 := T_even_aux T hT_zero hT_succ 6 ⟨3, rfl⟩
  rw [hT_succ 6]
  simp [Finset.sum_range_succ, Nat.choose, hT_zero, hT1, hT2, hT3, hT4, hT5, hT6]

private lemma twoU_aux (n : ℕ) (hn : 1 ≤ n) :
    2 * (T (2 * n + 1) / (2 : ℤ) ^ n) =
      - ∑ i ∈ Finset.range n,
        ((2 * n).choose (2 * i + 1) : ℤ)
          * (T (2 * i + 1) / (2 : ℤ) ^ i)
          * (T (2 * (n - 1 - i) + 1) / (2 : ℤ) ^ (n - 1 - i)) := by
  rw [U_rec_aux T hT_zero hT_succ n hn, mul_neg, Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i hi => ?_)
  rw [← mul_assoc, ← mul_assoc, two_mul_choose_odd_div_two_aux n i (Finset.mem_range.mp hi)]

private lemma mod3_aux (n : ℕ) (hn : 1 ≤ n) :
    Int.ModEq 3 (T (2 * n + 1) / (2 : ℤ) ^ n) ((-1 : ℤ) ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hU (i : ℕ) (hi : i < n) : T (2 * i + 1) / 2 ^ i ≡ (-1) ^ i [ZMOD 3] := by
      obtain rfl | hi' := Nat.eq_zero_or_pos i
      · simp [T_one_aux T hT_zero hT_succ]
      · exact ih i hi hi'
    have hsum : (∑ i ∈ Finset.range n, ((2 * n).choose (2 * i + 1) : ℤ)) ≡ 2 [ZMOD 3] := by
      rw [← Nat.cast_sum, Csum_aux n hn, Nat.cast_pow, Nat.cast_ofNat]
      have h : (2 : ℤ) ≡ -1 [ZMOD 3] := by decide
      have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
      exact (h.pow _).trans (by rw [hodd.neg_one_pow]; exact h.symm)
    refine Int.ModEq.cancel_left_div_gcd (m := 3) (c := 2) (by decide) ?_
    rw [twoU_aux T hT_zero hT_succ n hn]
    calc
      _ ≡ -(∑ i ∈ Finset.range n, ((2 * n).choose (2 * i + 1) : ℤ) * (-1) ^ (n - 1))
          [ZMOD 3] := by
        refine Int.ModEq.neg (Int.ModEq.sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have h := (hU i hi).mul (hU (n - 1 - i) (by omega))
        rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ n - 1)] at h
        rw [mul_assoc]
        exact h.mul_left _
      _ ≡ -(2 * (-1) ^ (n - 1)) [ZMOD 3] := by
        rw [← Finset.sum_mul]
        exact (hsum.mul_right _).neg
      _ = 2 * (-1) ^ n := by
        rw [← mul_neg, ← mul_neg_one, ← pow_succ, Nat.sub_add_cancel hn]

private lemma mod2_aux (n : ℕ) (hn : 2 ≤ n) : (2 : ℤ) ∣ (T (2 * n + 1) / (2 : ℤ) ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h2 : n = 2
    · subst n
      norm_num [T_five_aux T hT_zero hT_succ]
    by_cases h3 : n = 3
    · subst n
      norm_num [T_seven_aux T hT_zero hT_succ]
    rw [U_rec_aux T hT_zero hT_succ n (by omega)]
    refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
    rw [Finset.mem_range] at hi
    by_cases h2i : 2 ≤ i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ih i hi h2i) _) _
    · exact dvd_mul_of_dvd_right (ih (n - 1 - i) (by omega) (by omega)) _

end

/--
**Tangent numbers: 2-adic divisibility and a congruence mod 6.** Let $T \colon \mathbb{N} \to
\mathbb{Z}$ satisfy $T(0) = 0$ and, for every $m \in \mathbb{N}$,
$$T(m+1) = [m = 0] - \sum_{k=0}^{m} \binom{m}{k} T(k)\, T(m-k),$$
where $[m = 0]$ is $1$ if $m = 0$ and $0$ otherwise. Then for every $n \ge 1$, $2^n$ divides
$T(2n+1)$ and $T(2n+1)/2^n \equiv (-1)^n 4^{n-1} \pmod 6$.

These conditions determine $T$: its values are the coefficients of the exponential generating
function of $\tanh x$, the signed tangent numbers (unsigned, OEIS A009006). The source defines
the tangent numbers through $1 + \tanh x$, which agrees with this recurrence at odd indices.

Proves `Wanted` entry `tangentNumber_two_adic_divisibility_mod_six`.

Source: Kwang-Wu Chen, "An Interesting Lemma for Regular C-fractions,"
Journal of Integer Sequences 6 (2003), Article 03.4.8, Theorem (label
`thm.4`), equation (label `eq.38`), lines 362–369 (tangent numbers defined
at lines 351–360),
https://cs.uwaterloo.ca/journals/JIS/VOL6/Chen/chen53.tex
-/
theorem tangentNumber_two_adic_divisibility_mod_six
    (T : ℕ → ℤ)
    (hT_zero : T 0 = 0)
    (hT_succ : ∀ m : ℕ,
      T (m + 1) =
        (if m = 0 then 1 else 0) -
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * T k * T (m - k))
    (n : ℕ) (hn : 1 ≤ n) :
    ((2 : ℤ) ^ n ∣ T (2 * n + 1)) ∧
      Int.ModEq 6 (T (2 * n + 1) / (2 : ℤ) ^ n)
        ((-1 : ℤ) ^ n * 4 ^ (n - 1)) := by
  refine ⟨dvd_aux T hT_zero hT_succ n, ?_⟩
  by_cases hn2 : 2 ≤ n
  · have hU2 : (2 : ℤ) ∣ (T (2 * n + 1) / (2 : ℤ) ^ n) :=
      mod2_aux T hT_zero hT_succ n hn2
    have hV2 : (2 : ℤ) ∣ ((-1 : ℤ) ^ n * 4 ^ (n - 1)) := by
      have h42 : (2 : ℤ) ∣ (4 : ℤ) ^ (n - 1) := by
        have e2 : n - 1 = (n - 2) + 1 := by omega
        rw [e2, pow_succ]
        exact dvd_mul_of_dvd_right (by norm_num) _
      exact dvd_mul_of_dvd_right h42 _
    have hmod2 : Int.ModEq 2 (T (2 * n + 1) / (2 : ℤ) ^ n)
        ((-1 : ℤ) ^ n * 4 ^ (n - 1)) := by
      have eU := Int.modEq_zero_iff_dvd.mpr hU2
      have eV := Int.modEq_zero_iff_dvd.mpr hV2
      exact eU.trans eV.symm
    have hmod3U := mod3_aux T hT_zero hT_succ n hn
    have h43 : Int.ModEq 3 ((4 : ℤ) ^ (n - 1)) 1 := by
      have h41 : Int.ModEq 3 (4 : ℤ) 1 := by decide
      have h4p := Int.ModEq.pow (n - 1) h41
      rwa [one_pow] at h4p
    have hmod3 : Int.ModEq 3 (T (2 * n + 1) / (2 : ℤ) ^ n)
        ((-1 : ℤ) ^ n * 4 ^ (n - 1)) := by
      have hV : Int.ModEq 3 ((-1 : ℤ) ^ n * 4 ^ (n - 1)) ((-1 : ℤ) ^ n * 1) :=
        Int.ModEq.mul_left ((-1 : ℤ) ^ n) h43
      rw [mul_one] at hV
      exact hmod3U.trans hV.symm
    have hcop : Nat.Coprime (2 : ℤ).natAbs (3 : ℤ).natAbs := by decide
    have hcombo := (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2, hmod3⟩
    have h6 : (2 : ℤ) * 3 = 6 := by norm_num
    rw [h6] at hcombo
    exact hcombo
  · push Not at hn2
    have hn1 : n = 1 := by omega
    subst hn1
    have hU1 : T (2 * 1 + 1) / (2 : ℤ) ^ 1 = -1 := by
      have e : (2 : ℕ) * 1 + 1 = 3 := rfl
      have hT3 := T_three_aux T hT_zero hT_succ
      rw [e, hT3, pow_one]
      norm_num
    have hV1 : (-1 : ℤ) ^ 1 * 4 ^ (1 - 1) = -1 := by norm_num
    rw [hU1, hV1]

end MetaMathlibExt
