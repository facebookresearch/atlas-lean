/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeOfLargeA
import MathlibExt.NumberTheory.KGeneralizedFibonacciDiscriminant
import MathlibExt.NumberTheory.KFibonacciTruncatedRecurrence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# When the absolute discriminant is a generalized Fibonacci number

For a natural number `k ≥ 2`, let `F : ℤ → ℤ` vanish from `2 - k` through zero, satisfy
`F 1 = 1`, and obey the `k`-term Fibonacci recurrence at every integer index greater than
one. The absolute discriminant of `X^k - (1 + X + ⋯ + X^(k-1))` equals `F n` for some
natural number `n` exactly when `k = 2` or `k = 3`.

We evaluate a resultant with the derivative of a trinomial. For `k ≥ 128`, a hypothetical
solution gives integers `t ≥ 6` and `M` with `|M| ≤ 3t` and
`|M log 2 - (k - 2^t)| ≤ 12 t² / 2^t`. For large `t` we exclude such solutions by integrating
powers of `(x - 1) * (2 - x) / x` against `dx / x` from `1` to `2`. The remaining cases use
explicit estimates and finite checks.
-/

namespace MetaMathlibExt

open Polynomial Finset

private lemma correction_bound {k : ℕ} (hk : 0 < k) :
    ((k : ℝ) + 1) ^ (k + 1) < 3 * ((k : ℝ) + 1) * (k : ℝ) ^ k := by
  have hp : 0 < (k : ℝ) := by positivity
  have h : (1 + (k : ℝ)⁻¹) ^ k < 3 :=
    Real.one_add_inv_pow_le_exp.trans_lt Real.exp_one_lt_three
  rw [pow_succ]
  conv_lhs => lhs; rw [show (k : ℝ) + 1 = (1 + (k : ℝ)⁻¹) * k by field_simp, mul_pow]
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < (k : ℝ) ^ k * (k + 1 : ℝ) by positivity)]

private lemma positive_numerator {k : ℕ} (hk : 2 ≤ k) :
    0 < (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  rcases hk.eq_or_lt with h | h
  · subst k; norm_num
  have hpow : 3 * (k + 1) ≤ 2 ^ (k + 1) := by
    induction k, h using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  apply sub_pos.mpr
  have h' : (3 : ℝ) * (k + 1 : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast hpow
  exact_mod_cast (correction_bound (show 0 < k by omega)).trans_le
    (mul_le_mul_of_nonneg_right h' (by positivity))

-- Reducing the derivative of `(X - 1) P` modulo `P` leaves `(X - 1) P'`.
private lemma resultant_reduce {k : ℕ} (hk : 2 ≤ k) {P : ℤ[X]} (hP : P.Monic)
    (hd : P.natDegree = k) (h1 : P.eval 1 = 1 - k) :
    |P.resultant (derivative ((X - 1) * P)) k k| = ((k : ℤ) - 1) * |P.discr| := by
  have hder : derivative ((X - 1) * P) = (X - C 1) * derivative P + P * 1 := by
    simp [derivative_mul, add_comm]
  have hdeg := natDegree_derivative P
  have hm := resultant_mul_right P (X - C 1) (derivative P) k hd.le
  rw [natDegree_X_sub_C, hdeg, hd, show 1 + (k - 1) = k by omega,
    resultant_X_sub_C_right _ _ _ hd.le, h1] at hm
  have hr := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hd, hP.leadingCoeff] at hr
  rw [hder, resultant_add_mul_right _ _ _ _ _ (by simp) hd.le, hm, hr]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonpos (show 1 - (k : ℤ) ≤ 0 by omega), neg_sub]

private lemma resultant_eval {k : ℕ} (hk : 2 ≤ k) (P : ℚ[X]) (hd : P.natDegree ≤ k)
    (hg : (X - 1) * P = X ^ (k + 1) - C 2 * X ^ k + 1) :
    ((k : ℚ) - 1) * |P.resultant (derivative ((X - 1) * P)) k k| =
      |(2 : ℚ) ^ (k + 1) * k ^ k - ((k : ℚ) + 1) ^ (k + 1)| := by
  let a := (k : ℚ) + 1
  let z := 2 * (k : ℚ) / a
  have ha : 0 < a := by unfold a; positivity
  have haz : a * z = 2 * k := mul_div_cancel₀ _ ha.ne'
  have hz : a * (z - 1) = k - 1 := by unfold a at *; linarith
  have h0 := congrArg (eval (0 : ℚ)) hg
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C,
    zero_pow (show k ≠ 0 by omega), zero_pow (show k + 1 ≠ 0 by omega)] at h0
  have hp : P.coeff 0 = -1 := by rw [coeff_zero_eq_eval_zero]; linarith
  have he := congrArg (eval z) hg
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C] at he
  have heq : ((k : ℚ) - 1) * (a ^ k * P.eval z) =
      -(2 ^ (k + 1) * (k : ℚ) ^ k - a ^ (k + 1)) := by
    calc
      _ = a ^ k * a * ((z - 1) * P.eval z) := by rw [← hz]; ring
      _ = (a * z) ^ k * (a * z - 2 * a) + a ^ (k + 1) := by
        rw [he, mul_pow, pow_succ, pow_succ]; ring
      _ = _ := by rw [haz, mul_pow, pow_succ]; unfold a; ring
  have hder : derivative ((X - 1) * P) = C a * (X ^ (k - 1) * (X - C z)) := by
    rw [hg, derivative_add, derivative_sub, derivative_one, add_zero, derivative_X_pow,
      derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [show X ^ k = (X : ℚ[X]) ^ (k - 1) * X by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    have hc := congrArg (C : ℚ →+* ℚ[X]) haz
    rw [map_mul, map_mul] at hc
    change C a * _ - _ = _
    linear_combination (X ^ (k - 1)) * hc
  have hm := resultant_mul_right P (X ^ (k - 1)) (X - C z) k hd
  rw [natDegree_X_pow, natDegree_X_sub_C, Nat.sub_add_cancel (by omega),
    resultant_X_pow_right _ _ _ hd, hp, resultant_X_sub_C_right _ _ _ hd] at hm
  rw [hder, resultant_C_mul_right, hm]
  have h := congrArg abs heq
  rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℚ) - 1 by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith)] at h
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h

private lemma discriminant_formula (k : ℕ) (hk : 2 ≤ k) :
    |(X ^ k - ∑ i ∈ range k, X ^ i : ℤ[X]).discr| * ((k : ℤ) - 1) ^ 2 =
      2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  let S := ∑ i ∈ range k, (X : ℤ[X]) ^ i
  let P := (X : ℤ[X]) ^ k - S
  have hs : S.natDegree < k := by
    suffices S.natDegree ≤ k - 1 by omega
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (mem_range.mp hi)
  have hd : P.natDegree = k := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  have hm : P.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt (by exact_mod_cast hs))
  have h1 : P.eval 1 = 1 - k := by simp [P, S, eval_finsetSum]
  have hg : (X - 1) * P = X ^ (k + 1) - C 2 * X ^ k + 1 := by
    rw [show P = X ^ k - S from rfl, mul_sub, mul_comm _ S, show S * (X - 1) = _ from
      geom_sum_mul X k, pow_succ, map_ofNat]; ring
  let φ := Int.castRingHom ℚ
  have hg' := congrArg (Polynomial.map φ) hg
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one,
    map_X, Polynomial.map_pow, map_C] at hg'
  rw [map_ofNat φ] at hg'
  have h := resultant_eval hk (P.map φ) (natDegree_map_le.trans hd.le) hg'
  rw [show (X - 1) * P.map φ = ((X - 1) * P).map φ by simp, derivative_map,
    resultant_map_map] at h
  have hZ : ((k : ℤ) - 1) * |P.resultant (derivative ((X - 1) * P)) k k| =
      |2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)| := by
    simp only [φ, Int.coe_castRingHom] at h
    exact_mod_cast h
  rw [resultant_reduce hk hm hd h1, abs_of_pos (positive_numerator hk)] at hZ
  change |P.discr| * _ = _
  rw [← hZ]; ring

/-! ### A computable expression for the sequence -/

-- Use falling factorials: the lower argument stays small even at large indices.
private def bin (n j : ℕ) := n.descFactorial j / j.factorial

private def term (s j : ℕ) : ℤ :=
  (-1) ^ j * if s = 0 then 1 else
    (↑(2 ^ (s - 1) : ℕ)) * (2 * (bin (s + j) j : ℤ) - bin (s + j - 1) j)

private def partialSum (k n : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => partialSum k n j + term (n - 1 - (k + 1) * j) j

private def value (k n : ℕ) := partialSum k n ((n - 1) / (k + 1) + 1)

private lemma partialSum_eq (k n r : ℕ) :
    partialSum k n r = ∑ j ∈ range r, term (n - 1 - (k + 1) * j) j := by
  induction r with
  | zero => simp [partialSum]
  | succ r ih => rw [partialSum, ih, sum_range_succ]

private lemma choose_neg (s j : ℕ) :
    Ring.choose (-((s : ℤ) + 1)) j = (-1 : ℤ) ^ j * (↑((s + j).choose j)) := by
  rw [Ring.choose_neg, show (s : ℤ) + 1 + j - 1 = ↑(s + j) by omega,
    Ring.choose_natCast, Units.smul_def, smul_eq_mul]
  congr 1

private lemma term_eq (s j : ℕ) (hs : j = 0 → s ≠ 0) :
    2 * term s j = (2 : ℤ) ^ s * (Ring.choose (-((s : ℤ) + 1)) j -
      if j = 0 then 0 else Ring.choose (-((s : ℤ) + 1)) (j - 1)) := by
  simp only [term, bin, ← Nat.choose_eq_descFactorial_div_factorial, choose_neg,
    Nat.cast_pow, Nat.cast_ofNat]
  cases j with
  | zero =>
    cases s with
    | zero => exact (hs rfl rfl).elim
    | succ s => simp [pow_succ, mul_comm]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases s with
    | zero => simp [pow_succ]; ring
    | succ s =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        show s.succ + j.succ = (s.succ + j).succ by omega,
        Nat.choose_succ_succ (s.succ + j) j, Nat.cast_add, pow_succ]
      ring

private lemma value_eq (k n : ℕ) (hn : 2 ≤ n) :
    (value k n : ℚ) = kFibonacciBinomialTruncation k n := by
  rw [value, partialSum_eq, Int.cast_sum, kFibonacciBinomialTruncation, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hle := (Nat.le_div_iff_mul_le (show 0 < k + 1 by omega)).mp
    (show j ≤ (n - 1) / (k + 1) by simpa using mem_range.mp hj)
  rw [mul_comm j] at hle
  let s := n - 1 - (k + 1) * j
  have hs : j = 0 → s ≠ 0 := by rintro rfl; simp [s]; omega
  have he : (n : ℤ) - 2 = ↑(s + (k + 1) * j) - (1 : ℤ) := by
    unfold s; generalize (k + 1) * j = a at *; omega
  have hh : (((k + 1) * j : ℕ) : ℤ) - n = -((s : ℤ) + 1) := by
    unfold s; generalize (k + 1) * j = a at *; omega
  rw [hh, he, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, pow_add]
  have ht := congrArg (Int.cast (R := ℚ)) (term_eq s j hs)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at ht
  change (term s j : ℚ) = _
  rw [show (term s j : ℚ) = (2 * (term s j : ℚ)) / 2 by ring, ht]
  field_simp

section Sequence

variable {k : ℕ} {F : ℤ → ℤ}
variable (hk : 2 ≤ k) (hz : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0)
variable (ho : F 1 = 1) (hr : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ range k, F (n - 1 - (i : ℤ)))

include hk hz ho hr in
private lemma sequence_value (n : ℕ) (hn : 2 ≤ n) : F n = value k n := by
  let G : ℕ → ℤ := fun i => F ((i : ℤ) - k + 2)
  have h0 (i : ℕ) (hi : i < k - 1) : G i = 0 := hz _ (by omega) (by omega)
  have h1 : G (k - 1) = 1 := by
    unfold G
    rwa [show ((k - 1 : ℕ) : ℤ) - k + 2 = 1 by omega]
  have hrec (m : ℕ) : G (m + k) = ∑ i ∈ range k, G (m + i) := by
    rw [← sum_range_reflect]
    unfold G
    rw [hr _ (by omega)]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  have h := kFibonacci_eq_kFibonacciBinomialTruncation k n hk hn G h0 h1 hrec
  rw [← value_eq _ _ hn, show G (n + k - 2) = F n by unfold G; congr 1; omega] at h
  exact_mod_cast h

include hk hz ho hr in
private lemma sequence_mono : Monotone fun n : ℕ => F n := by
  apply monotone_nat_of_le_succ
  intro i
  change F i ≤ F (↑(i + 1 : ℕ))
  by_cases hi : i = 0
  · subst i; simp [hz 0 (by omega) (by decide), ho]
  rw [hr (↑(i + 1 : ℕ)) (by omega)]
  have h := single_le_sum (f := fun j : ℕ => F (↑(i + 1 : ℕ) - 1 - (j : ℤ)))
    (fun j hj => recurrence_nonneg_int hz ho hr _ (by have := mem_range.mp hj; omega))
    (mem_range.mpr (by omega : 0 < k))
  rwa [show (↑(i + 1 : ℕ) - 1 - (↑(0 : ℕ) : ℤ)) = i by omega] at h

-- The first subtraction of `F 1` is the largest possible normalized loss.
include hk hz ho hr in
private lemma sequence_loss (m : ℕ) :
    F ((m : ℤ) + 2) ≤ 2 ^ m ∧
    (2 ^ m - F ((m : ℤ) + 2)) * 2 ^ k ≤ (m : ℤ) * 2 ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have h := sequence_value hk hz ho hr 2 le_rfl
      have h2 : value k 2 = 1 := by
        rw [value, Nat.div_eq_of_lt (by omega)]
        simp [partialSum, term, bin]
      norm_num [h2] at h
      simp [h]
    | succ m =>
      have hs := recurrence_step hr hk (t := (m : ℤ) + 2) (by omega)
      have h0 := recurrence_nonneg_int hz ho hr ((m : ℤ) + 2 - k) (by omega)
      obtain ⟨hu, hl⟩ := ih m (by omega)
      have hp : F ((m : ℤ) + 2 - k) * 2 ^ k ≤ 2 ^ (m + 1) := by
        by_cases h : m < k
        · rcases lt_or_eq_of_le (show (m : ℤ) + 2 - k ≤ 1 by omega) with h' | h'
          · rw [hz _ (by omega) h', zero_mul]; positivity
          · rw [h', ho, show m + 1 = k by omega, one_mul]
        · have h' := (ih (m - k) (by omega)).1
          rw [show ((m - k : ℕ) : ℤ) + 2 = m + 2 - k by omega] at h'
          apply (mul_le_mul_of_nonneg_right h' (show (0 : ℤ) ≤ 2 ^ k by positivity)).trans
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Nat.cast_succ, add_right_comm (m : ℤ) 1 2, pow_succ]
      rw [pow_succ] at hp
      constructor
      · linarith
      · linear_combination 2 * hl + hp - (2 ^ k) * hs

end Sequence

private def top (k : ℕ) : ℕ := 2 ^ (k + 1) * k ^ k - (k + 1) ^ (k + 1)

private lemma top_eq {k : ℕ} (hk : 2 ≤ k) :
    (top k : ℤ) = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) := by
  have h := (sub_pos.mp (positive_numerator hk)).le
  rw [top, Int.natCast_sub (by exact_mod_cast h)]
  push_cast
  rfl

-- The binary length supplies a candidate. Check the bracket rather than relying on the guess.
private def small (k : ℕ) : Bool :=
  let i := (top k / (k - 1) ^ 2).log2 + 2
  let v := fun j => value k j * ((k : ℤ) - 1) ^ 2
  let e : ℤ := top k
  v i < e && (e < v (i + 1) || (v (i + 1) < e && e < v (i + 2)))

private lemma small_check : (List.range' 4 124).all small = true := by decide +kernel

section Small

variable {k : ℕ} {F : ℤ → ℤ}
variable (hk : 2 ≤ k) (hz : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0)
variable (ho : F 1 = 1) (hr : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ range k, F (n - 1 - (i : ℤ)))

include hk hz ho hr in
private lemma exclude_small (h4 : 4 ≤ k) (h128 : k < 128) (n : ℕ)
    (he : F n * ((k : ℤ) - 1) ^ 2 = (top k : ℤ)) : False := by
  have h := List.all_eq_true.mp small_check k
    (List.mem_range'.mpr ⟨k - 4, by omega, by omega⟩)
  let i := (top k / (k - 1) ^ 2).log2 + 2
  let v : ℕ → ℤ := fun j => F j * ((k : ℤ) - 1) ^ 2
  have hm : Monotone v := fun a b hab =>
    mul_le_mul_of_nonneg_right (sequence_mono hk hz ho hr hab) (sq_nonneg _)
  have hbracket (a : ℕ) (hl : v a < (top k : ℤ)) (hu : (top k : ℤ) < v (a + 1)) : False := by
    change v n = _ at he
    rcases le_or_gt n a with h' | h'
    · exact (hm h').not_gt (he.symm ▸ hl)
    · exact (hm h').not_gt (he.symm ▸ hu)
  simp only [small, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hi : 2 ≤ i := by unfold i; omega
  rw [← sequence_value hk hz ho hr i hi, ← sequence_value hk hz ho hr (i + 1) (by omega),
    ← sequence_value hk hz ho hr (i + 2) (by omega)] at h
  rcases h with ⟨hl, hu | ⟨hl', hu⟩⟩
  · exact hbracket i hl hu
  · exact hbracket (i + 1) hl' hu

end Small

/-! ### Low binary digits -/

private lemma last_coefficient (s r : ℕ) (hs : 2 ≤ s) :
    (s : ℤ) * term s r = (-1 : ℤ) ^ r *
      ↑(2 ^ (s - 1) * (s + 2 * r) * (s + r - 1).choose r : ℕ) := by
  have h := Nat.choose_mul_succ_eq (s + r - 1) r
  rw [show s + r - 1 + 1 = s + r by omega, show s + r - r = s by omega] at h
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_mul, Nat.cast_add] at h'
  simp only [term, ite_eq_right (show s ≠ 0 by omega), bin,
    ← Nat.choose_eq_descFactorial_div_factorial, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  linear_combination -2 * (-1 : ℤ) ^ r * (↑(2 ^ (s - 1) : ℕ) : ℤ) * h'

private lemma last_order {s r k h : ℕ} (hk : 128 ≤ k) (hs : 2 ≤ s) (hsk : s ≤ k)
    (hr : r ≤ h + 1) (hh : h = Nat.log 2 k) (hl : 8 * h ≤ k)
    (hd : (2 : ℤ) ^ (k + 1) ∣ term s r * ((k : ℤ) - 1) ^ 2) : k ≤ s + 4 * h := by
  have hd' := dvd_mul_of_dvd_right hd (s : ℤ)
  rw [← mul_assoc, last_coefficient _ _ hs, ← Int.natAbs_dvd_natAbs] at hd'
  rw [show (k : ℤ) - 1 = ↑(k - 1) by omega] at hd'
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg,
    Int.natAbs_one, show (2 : ℤ).natAbs = 2 by rfl, one_pow, one_mul] at hd'
  have hc : 0 < (s + r - 1).choose r := Nat.choose_pos (by omega)
  have hbig : s + 2 * r < 2 ^ (h + 2) := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    rw [← hh] at hpow
    rw [pow_succ]; omega
  have ha := Nat.factorization_choose_le_log (p := 2) (n := s + 2 * r) (k := 1)
  have hb := Nat.log_lt_of_lt_pow (by omega : s + 2 * r ≠ 0) hbig
  have he := Nat.factorization_choose_le_log (p := 2) (n := s + r - 1) (k := r)
  have hf := Nat.log_mono_right (b := 2) (show s + r - 1 ≤ s + 2 * r by omega)
  have hg := (Nat.factorization_choose_le_log (p := 2) (n := k - 1) (k := 1)).trans
    (Nat.log_mono_right (Nat.sub_le k 1))
  rw [Nat.choose_one_right] at ha hg
  have hsq : (k - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by positivity) hsq),
    Nat.factorization_mul (by positivity) hsq, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul] at hd'
  omega

private lemma remainder_window {k n r s h : ℕ} (hk : 128 ≤ k) (hs : 2 ≤ s) (hsk : s ≤ k)
    (hr : r ≤ h + 1) (hh : h = Nat.log 2 k) (hl : 8 * h ≤ k)
    (hdiv : r = (n - 1) / (k + 1)) (he : n - 1 = (k + 1) * r + s)
    (hval : value k n * ((k : ℤ) - 1) ^ 2 =
      2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    2 ∣ k + 1 ∧ k ≤ s + 4 * h := by
  have hsum : (2 : ℤ) ^ (k + 1) ∣ partialSum k n r := by
    rw [partialSum_eq]
    refine dvd_sum fun j hj => ?_
    have hmul := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [Nat.mul_succ] at hmul
    have hle : k + 1 ≤ n - 1 - (k + 1) * j - 1 := by omega
    rw [term, ite_eq_right (by omega), Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ hle) _) _
  rw [value, ← hdiv, partialSum, show n - 1 - (k + 1) * r = s by omega] at hval
  have ht : (2 : ℤ) ∣ term s r := by
    rw [term, ite_eq_right (by omega), Nat.cast_pow, Nat.cast_ofNat]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have h2 : (2 : ℤ) ∣ (k : ℤ) + 1 := by
    apply Int.Prime.dvd_pow' Nat.prime_two (k := k + 1)
    rw [← sub_sub_cancel (2 ^ (k + 1) * (k : ℤ) ^ k) (((k : ℤ) + 1) ^ (k + 1)), ← hval]
    have hd : (2 : ℤ) ∣ 2 ^ (k + 1) := dvd_pow_self _ (by omega)
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_add (hd.trans hsum) ht) _)
  refine ⟨by exact_mod_cast h2, last_order hk hs hsk hr hh hl ?_⟩
  rw [add_mul] at hval
  rw [← add_sub_cancel_left (partialSum k n r * ((k : ℤ) - 1) ^ 2)
      (term s r * ((k : ℤ) - 1) ^ 2), hval]
  exact dvd_sub (dvd_sub (dvd_mul_right _ _) (pow_dvd_pow_of_dvd h2 _))
    (dvd_mul_of_dvd_left hsum _)

private lemma index_range {k n h : ℕ} (hk : 128 ≤ k) (hh : h = Nat.log 2 k)
    (h7 : 7 ≤ h) (hl : 8 * h ≤ k)
    (hb : (k : ℝ) + 1.99 + ((k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1)) /
        Real.log 2 < n ∧
      (n : ℝ) < (k : ℝ) + 3.01 + ((k : ℝ) * Real.log k - 2 * Real.log ((k : ℝ) - 1)) /
        Real.log 2) : h * (k + 1) < n ∧ n < (h + 2) * (k + 1) := by
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have h7' : (7 : ℝ) ≤ h := by exact_mod_cast h7
  have hl' : (8 : ℝ) * h ≤ k := by exact_mod_cast hl
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := Real.log_le_log (show (0 : ℝ) < 2 ^ h by positivity)
    (show (2 : ℝ) ^ h ≤ k by rw [hh]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have hq := Real.log_le_log (show (0 : ℝ) < k by linarith)
    (show (k : ℝ) ≤ 2 ^ (h + 1) by rw [hh]; exact_mod_cast
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le)
  rw [Real.log_pow] at hp hq
  push_cast at hq
  have hj := Real.log_le_log (show 0 < (k : ℝ) - 1 by linarith) (by linarith : (k : ℝ) - 1 ≤ k)
  have hj' := Real.log_nonneg (show 1 ≤ (k : ℝ) - 1 by linarith)
  have ha : ((k : ℝ) - 2) * h ≤ (k * Real.log k - 2 * Real.log ((k : ℝ) - 1)) /
      Real.log 2 := by
    rw [le_div_iff₀ hpos]
    nlinarith only [hj, mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith) (sub_nonneg.mpr hp)]
  have hc : (k * Real.log k - 2 * Real.log ((k : ℝ) - 1)) / Real.log 2 ≤
      (k : ℝ) * (h + 1 : ℝ) := by
    rw [div_le_iff₀ hpos]
    nlinarith only [hj', mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hq)]
  have hlow : (h : ℝ) * (k + 1 : ℝ) < n := by linarith [hb.1]
  have hupp : (n : ℝ) < (h + 2 : ℝ) * (k + 1 : ℝ) := by linarith [hb.2]
  exact_mod_cast And.intro hlow hupp

-- Write `n - 1 = r (k + 1) + s`; unless `s ≤ 1`, it lies close to the next multiple.
private lemma shifted_index {k n : ℕ} (hk : 128 ≤ k) {h : ℕ} (hh : h = Nat.log 2 k)
    (h7 : 7 ≤ h) (hl : 8 * h ≤ k) (hn : h * (k + 1) < n) (hn' : n < (h + 2) * (k + 1))
    (hval : value k n * ((k : ℤ) - 1) ^ 2 =
      2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    ∃ (t : ℕ) (M : ℤ), 6 ≤ t ∧ 2 ^ t ≤ 2 * k ∧ -2 * (t : ℤ) ≤ M ∧ M ≤ 3 * (t : ℤ) ∧
      (M ≠ 0 ∨ k ≠ 2 ^ t) ∧ (n : ℤ) = (t + 1 : ℤ) * (k + 1 : ℤ) + M - 3 * t + 2 := by
  let r := (n - 1) / (k + 1)
  let s := (n - 1) % (k + 1)
  have he : n - 1 = (k + 1) * r + s := (Nat.div_add_mod _ _).symm
  have hs : s ≤ k := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hr : h ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by omega)
  have hr' : r ≤ h + 1 := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr ((Nat.sub_le n 1).trans_lt hn'))
  have hpow : 2 ^ r ≤ 2 * k := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hr').trans
    rw [pow_succ, hh, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have he' : (n : ℤ) = (r : ℤ) * (k + 1 : ℤ) + s + 1 := by
    rw [mul_comm, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← Nat.cast_mul]
    omega
  by_cases hsmall : s ≤ 1
  · refine ⟨r - 1, 3 * ((r - 1 : ℕ) : ℤ) - 1 + s, by omega,
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le r 1)).trans hpow,
      by omega, by omega, Or.inl (by omega), ?_⟩
    rw [show ((r - 1 : ℕ) : ℤ) + 1 = r by omega, he']; ring
  obtain ⟨heven, hrem⟩ := remainder_window hk (by omega) hs hr' hh hl rfl he hval
  have hne : k ≠ 2 ^ r := by
    have hd : 2 ∣ 2 ^ r := dvd_pow_self _ (by omega)
    omega
  refine ⟨r, 3 * (r : ℤ) - 2 + s - k, by omega, hpow, by omega, by omega,
    Or.inr hne, ?_⟩
  rw [he']; ring

/-! ### A narrow interval about a power of two -/

open Real

private lemma log_loss {X Y k : ℝ} (hk : 0 < k) (hp : 0 < Y) (hx : X ≤ Y)
    (he : (Y - X) * (k + 1) ≤ Y) :
    0 < X ∧ log X ≤ log Y ∧ log Y ≤ log X + 1 / k := by
  have h : 0 < X := by nlinarith [mul_pos hp hk]
  refine ⟨h, log_le_log h hx, ?_⟩
  have hb : Y / X - 1 ≤ 1 / k := by
    rw [sub_le_iff_le_add, div_le_iff₀ h, add_mul, div_mul_eq_mul_div, one_mul,
      ← sub_le_iff_le_add, le_div_iff₀ hk]
    linarith
  have ha := (log_le_sub_one_of_pos (div_pos hp h)).trans hb
  rw [log_div hp.ne' h.ne'] at ha
  linarith

private lemma cube_le_two_pow {k : ℕ} (hk : 128 ≤ k) : (k + 1) ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h' := Nat.pow_le_pow_left (show 4 * (k + 1 + 1) ≤ 5 * (k + 1) by omega) 3
    rw [mul_pow, mul_pow] at h'
    omega

private lemma logarithmic_equation {k n t : ℕ} {M A : ℤ} (hk : 128 ≤ k) (hn : 2 ≤ n)
    (hu : n ≤ (k + 1) ^ 2) (hi : (n : ℤ) = (t + 1 : ℤ) * (k + 1 : ℤ) + M - 3 * t + 2)
    (he : A * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1))
    (hf : A ≤ 2 ^ (n - 2) ∧ (2 ^ (n - 2) - A) * 2 ^ k ≤ ((n - 2 : ℕ) : ℤ) * 2 ^ (n - 2)) :
    |(M : ℝ) * log 2 - (((k : ℝ) - 2) * log (k / (2 : ℝ) ^ t) +
      2 * log ((k : ℝ) / (k - 1 : ℝ)))| ≤ 1 / (k : ℝ) := by
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hp' : 0 < (k : ℝ) - 1 := by linarith
  let N := (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k
  have hpow : ((k : ℝ) + 1) ^ 3 ≤ 2 ^ k := by exact_mod_cast cube_le_two_pow hk
  have hm : ((n - 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.sub_le n 2).trans hu
  have ha : (A : ℝ) ≤ 2 ^ (n - 2) := by exact_mod_cast hf.1
  have ha' : (2 ^ (n - 2) - (A : ℝ)) * 2 ^ k ≤ ((n - 2 : ℕ) : ℝ) * 2 ^ (n - 2) := by
    exact_mod_cast hf.2
  have hb : (2 ^ (n - 2) - (A : ℝ)) * (k + 1 : ℝ) ≤ 2 ^ (n - 2) := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ k by positivity)
    have hx : ((n - 2 : ℕ) : ℝ) * (k + 1 : ℝ) ≤ 2 ^ k := by
      apply (mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ k + 1)).trans
      rwa [← pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ha' (by positivity : (0 : ℝ) ≤ k + 1),
      mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 2 ^ (n - 2))]
  obtain ⟨hap, h1, h2⟩ := log_loss hp (by positivity) ha hb
  have he' : (A : ℝ) * ((k : ℝ) - 1) ^ 2 = N - ((k : ℝ) + 1) ^ (k + 1) := by
    unfold N; exact_mod_cast he
  have hc : (N - (A : ℝ) * ((k : ℝ) - 1) ^ 2) * (k + 1 : ℝ) ≤ N := by
    rw [he', sub_sub_cancel]
    have h : 3 * (k + 1 : ℝ) * (k + 1) ≤ 2 ^ (k + 1) := by
      rw [pow_succ]
      nlinarith only [hpow, mul_nonneg (show (0 : ℝ) ≤ k + 1 - 3 by linarith)
        (sq_nonneg (k + 1 : ℝ)), sq_nonneg (k + 1 : ℝ)]
    unfold N
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k : ℝ) ^ k),
      mul_le_mul_of_nonneg_right (correction_bound (show 0 < k by omega)).le
        (by positivity : (0 : ℝ) ≤ k + 1)]
  have hd : (A : ℝ) * ((k : ℝ) - 1) ^ 2 ≤ N := by rw [he']; exact sub_le_self _ (by positivity)
  obtain ⟨-, h3, h4⟩ := log_loss hp (by unfold N; positivity) hd hc
  unfold N at h3 h4
  rw [log_pow, Nat.cast_sub hn, Nat.cast_ofNat] at h1 h2
  rw [log_mul hap.ne' (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_pow] at h3 h4
  rw [log_div hp.ne' (by positivity), log_pow, log_div hp.ne' hp'.ne']
  have hi' : (n : ℝ) = (t + 1 : ℝ) * (k + 1 : ℝ) + M - 3 * t + 2 := by exact_mod_cast hi
  push_cast at h3 h4
  rw [hi'] at h1 h2
  apply abs_le.mpr
  constructor <;> linarith only [h1, h2, h3, h4]

private lemma log_trap {k H x : ℝ} (hk : 128 ≤ k) (hH : 0 < H) (hH' : H ≤ 2 * k)
    (h : |x - ((k - 2) * log (k / H) + 2 * log (k / (k - 1)))| ≤ 1 / k) :
    (k - H) * (k - 2) + 1 ≤ x * k ∧ x * H ≤ (k - H) * (k - 2) + 8 := by
  have hp : 0 < k := by linarith
  have h1 : 0 < k - 1 := by linarith
  have lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (a - b) / a ≤ log (a / b) := by
    have hl := one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [sub_div, div_self ha.ne']
    rwa [inv_div] at hl
  have upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : log (a / b) ≤ (a - b) / b := by
    rw [sub_div, div_self hb.ne']
    exact log_le_sub_one_of_pos (div_pos ha hb)
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  constructor
  · have ha := mul_le_mul_of_nonneg_left (lower k H hp hH) (show 0 ≤ k - 2 by linarith)
    have hb := lower k (k - 1) hp h1
    rw [show k - (k - 1) = 1 by ring] at hb
    rw [← div_le_iff₀ hp, add_div, mul_comm (k - H), mul_div_assoc]
    linarith
  · have ha := mul_le_mul_of_nonneg_left (upper k H hp hH) (show 0 ≤ k - 2 by linarith)
    have hb := upper k (k - 1) hp h1
    rw [show k - (k - 1) = 1 by ring] at hb
    have hc : 2 * (1 / (k - 1)) + 1 / k ≤ 4 / k := by field_simp; linarith
    have hd : 4 / k ≤ 8 / H := by rw [div_le_div_iff₀ hp hH]; linarith
    rw [← le_div_iff₀ hH, add_div, mul_comm (k - H), mul_div_assoc]
    linarith

private lemma near_dyadic {k H M t : ℝ} (hk : 128 ≤ k) (hH : 0 < H) (hH' : H ≤ 2 * k)
    (ht : 6 ≤ t) (hm : -2 * t ≤ M) (hm' : M ≤ 3 * t)
    (hl : (k - H) * (k - 2) + 1 ≤ M * log 2 * k)
    (hu : M * log 2 * H ≤ (k - H) * (k - 2) + 8) :
    |M * log 2 - (k - H)| ≤ 12 * t ^ 2 / H := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 7 / 10 := by linarith [log_two_lt_d9]
  have htp : 0 ≤ t := by linarith
  have hml : -14 / 10 * t ≤ M * log 2 := by
    linarith only [mul_le_mul_of_nonneg_right hm h2.le, mul_le_mul_of_nonneg_left h2' htp]
  have hmu : M * log 2 ≤ 21 / 10 * t := by
    linarith only [mul_le_mul_of_nonneg_right hm' h2.le, mul_le_mul_of_nonneg_left h2' htp]
  have hdl : -3 * t ≤ k - H := by
    apply le_of_mul_le_mul_right _ (show 0 < k - 2 by linarith)
    nlinarith only [hu, mul_le_mul_of_nonneg_right hml hH.le,
      mul_le_mul_of_nonneg_left hH' htp, mul_nonneg (sub_nonneg.mpr hk) htp, ht]
  have hdu : k - H ≤ 3 * t := by
    apply le_of_mul_le_mul_right _ (show 0 < k - 2 by linarith)
    nlinarith only [hl, mul_le_mul_of_nonneg_right hmu (show 0 ≤ k by linarith),
      mul_nonneg (sub_nonneg.mpr hk) htp, ht]
  rw [abs_le, ← neg_div, div_le_iff₀ hH, le_div_iff₀ hH]
  constructor
  · have hc : (k - H - M * log 2) * k ≤ 6 * t := by linarith only [hl, hdu]
    by_cases h : 0 ≤ k - H - M * log 2
    · nlinarith only [hc, mul_le_mul_of_nonneg_left hH' h, mul_nonneg htp (sub_nonneg.mpr ht), ht]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hH.le, sq_nonneg t]
  · nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hdl) (sub_nonneg.mpr hdu), hdl,
      mul_nonneg htp (sub_nonneg.mpr ht), ht]

/-! ### Finite check of the logarithmic interval -/

-- Most pairs fail one of the two tests before evaluating the binomial sum.
private def test (t : ℕ) (m d : ℤ) : Bool :=
  let H : ℤ := ↑(2 ^ t : ℕ)
  let k := H + d
  let n := (t + 1 : ℤ) * (k + 1) + m - 3 * t + 2
  if (m != 0 || d != 0) && k ≥ 128 &&
      (d * (k - 2) + 1) * 1000000000 ≤ (m * 693147180 + 3 * t) * k &&
      (m * 693147180 - 3 * t) * H ≤ (d * (k - 2) + 8) * 1000000000 then
    value k.toNat n.toNat * (k - 1) ^ 2 != ↑(top k.toNat)
  else true

private def testT (t : ℕ) : Bool :=
  (List.range (6 * t + 1)).all fun i =>
    let m : ℤ := (i : ℤ) - 3 * t
    (List.range 17).all fun j => test t m (m * 693147180 / 1000000000 + j - 8)

private lemma first_checks : (List.range' 6 10).all testT = true := by decide +kernel

private lemma next_checks : (List.range' 16 19).all testT = true := by decide +kernel

private lemma checked_interval {t : ℕ} (hl : 6 ≤ t) (hu : t < 35) : testT t = true := by
  by_cases h : t < 16
  · exact List.all_eq_true.mp first_checks t (List.mem_range'.mpr ⟨t - 6, by omega, by omega⟩)
  · exact List.all_eq_true.mp next_checks t (List.mem_range'.mpr ⟨t - 16, by omega, by omega⟩)

private lemma uniform_error {t : ℕ} (ht : 6 ≤ t) : (12 : ℝ) * (t : ℝ) ^ 2 / 2 ^ t ≤ 7 := by
  rw [div_le_iff₀ (by positivity)]
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : (6 : ℝ) ≤ t := by exact_mod_cast ht
    rw [Nat.cast_succ, pow_succ 2 t]
    nlinarith [sq_nonneg ((t : ℝ) - 6)]

private lemma finite_trap {t k n : ℕ} {M : ℤ} (ht : 6 ≤ t) (ht' : t < 35)
    (hk : 128 ≤ k) (hm : |M| ≤ 3 * (t : ℤ)) (hne : M ≠ 0 ∨ k ≠ 2 ^ t)
    (hi : (n : ℤ) = (t + 1 : ℤ) * (k + 1 : ℤ) + M - 3 * t + 2)
    (he : value k n * ((k : ℤ) - 1) ^ 2 = (top k : ℤ))
    (hclose : |(M : ℝ) * log 2 - (k - (2 : ℝ) ^ t)| ≤ 12 * (t : ℝ) ^ 2 / 2 ^ t)
    (hl : (k - (2 : ℝ) ^ t) * (k - 2) + 1 ≤ (M : ℝ) * log 2 * k)
    (hu : (M : ℝ) * log 2 * 2 ^ t ≤ (k - (2 : ℝ) ^ t) * (k - 2) + 8)
    (hcheck : testT t = true) : False := by
  let d : ℤ := (k : ℤ) - ↑(2 ^ t : ℕ)
  let X : ℝ := (M : ℝ) * 693147180
  have hm' : |(M : ℝ)| ≤ 3 * (t : ℝ) := by exact_mod_cast hm
  have ha : |(M : ℝ) * (1000000000 * log 2 - 693147180)| ≤ 3 * (t : ℝ) * 1 := by
    rw [abs_mul]
    exact mul_le_mul hm' (abs_le.mpr (by constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]))
      (abs_nonneg _) (by positivity)
  have hb : (M : ℝ) * log 2 * 1000000000 ≤ X + 3 * t := by
    unfold X; linarith only [(abs_le.mp ha).2]
  have hc : X - 3 * t ≤ (M : ℝ) * log 2 * 1000000000 := by
    unfold X; linarith only [(abs_le.mp ha).1]
  have hlo : (d * (k - 2 : ℤ) + 1) * 1000000000 ≤ (M * 693147180 + 3 * t) * k := by
    have h := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) k)
    unfold X at h
    unfold d
    exact_mod_cast (show ((k - (2 : ℝ) ^ t) * (k - 2) + 1) * 1000000000 ≤
      (M * 693147180 + 3 * (t : ℝ)) * k by linarith only [h, hl])
  have hhi : (M * 693147180 - 3 * t) * ↑(2 ^ t : ℕ) ≤ (d * (k - 2 : ℤ) + 8) * 1000000000 := by
    have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ (2 : ℝ) ^ t by positivity)
    unfold X at h
    unfold d
    exact_mod_cast (show (M * 693147180 - 3 * (t : ℝ)) * 2 ^ t ≤
      ((k - (2 : ℝ) ^ t) * (k - 2) + 8) * 1000000000 by linarith only [h, hu])
  have hbound : |M * 693147180 - d * 1000000000| ≤ (8000000000 : ℤ) := by
    have h := abs_le.mp (hclose.trans (uniform_error ht))
    have htr : (t : ℝ) < 35 := by exact_mod_cast ht'
    unfold d
    unfold X at hb hc
    exact_mod_cast (show |(M : ℝ) * 693147180 - (k - (2 : ℝ) ^ t) * 1000000000| ≤ 8000000000 by
      rw [abs_le]; constructor <;> linarith only [h.1, h.2, htr, hb, hc])
  rw [abs_le] at hm hbound
  let i := (M + 3 * t).toNat
  let j := (d + 8 - M * 693147180 / 1000000000).toNat
  have h1 := List.all_eq_true.mp hcheck i (List.mem_range.mpr (by unfold i; omega))
  dsimp only at h1
  rw [show (i : ℤ) - 3 * t = M by unfold i; omega] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by unfold j; omega))
  rw [show M * 693147180 / 1000000000 + j - 8 = d by unfold j; omega] at h2
  have hne' : M ≠ 0 ∨ d ≠ 0 := by unfold d; omega
  have hk' : (128 : ℤ) ≤ k := by omega
  simp only [test, show (↑(2 ^ t : ℕ) : ℤ) + d = k by unfold d; omega, ← hi,
    Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
    hne', hk', hlo, hhi, and_self, ↓reduceIte, he, ne_eq, not_true_eq_false] at h2

private lemma medium_gap {t : ℕ} {M d : ℤ} (ht : 35 ≤ t) (ht' : t < 2048)
    (hm : |M| ≤ 3 * (t : ℤ)) (hne : M ≠ 0 ∨ d ≠ 0) :
    12 * (t : ℝ) ^ 2 / 2 ^ t < |(M : ℝ) * log 2 - d| := by
  have hsmall : 12 * (t : ℝ) ^ 2 / 2 ^ t ≤ 1 / 10 ^ 6 := by
    rw [div_le_iff₀ (by positivity)]
    clear ht' hm
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have h : (35 : ℝ) ≤ t := by exact_mod_cast ht
      rw [Nat.cast_succ, pow_succ 2 t]
      nlinarith [sq_nonneg ((t : ℝ) - 35)]
  have hm' : |M| ≤ 6144 := by omega
  have hd : 287209 * M - 414355 * d ≠ 0 := by
    intro heq
    have h : M = 414355 * (36744 * d - 25469 * M) := by linear_combination 36744 * heq
    rw [abs_le] at hm'
    omega
  have hg : (1 : ℝ) ≤ |287209 * (M : ℝ) - 414355 * d| := by exact_mod_cast Int.one_le_abs hd
  have he : |(M : ℝ) * (log 2 - 287209 / 414355)| ≤ 6144 * (1 / 10 ^ 10) := by
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hm') log_two_near_10 (abs_nonneg _) (by norm_num)
  apply hsmall.trans_lt
  rcases le_abs.mp hg with h | h <;> apply lt_abs.mpr
  · left; linarith only [h, (abs_le.mp he).1]
  · right; linarith only [h, (abs_le.mp he).2]

/-! ### Integral linear forms in `log 2` -/

open MeasureTheory

private noncomputable def kernelFn (x : ℝ) := (x - 1) * (2 - x) / x

-- Keep the factor `2 ^ b` inside the moment to clear the denominator at the endpoint `2`.
private noncomputable def integrand (m a b : ℕ) (x : ℝ) : ℝ :=
  2 ^ b * kernelFn x ^ m * x ^ ((a : ℤ) - b - 1)

private noncomputable def moment (m a b : ℕ) : ℝ := ∫ x in (1 : ℝ)..2, integrand m a b x

private lemma integrand_int (m a b : ℕ) : IntervalIntegrable (integrand m a b) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  have hx' : x ≠ 0 := by linarith [hx.1]
  unfold integrand kernelFn
  fun_prop (disch := simp [hx'])

private lemma moment_step (m a b : ℕ) :
    moment (m + 1) a b = 3 * moment m a b - moment m (a + 1) b - moment m a (b + 1) := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((integrand_int m a b).const_mul _) (integrand_int m (a + 1) b),
    ← intervalIntegral.integral_sub (((integrand_int m a b).const_mul _).sub
      (integrand_int m (a + 1) b)) (integrand_int m a (b + 1))]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
  have hx' : x ≠ 0 := by linarith [hx.1]
  simp only [integrand, Nat.cast_succ, pow_succ,
    show (a : ℤ) + 1 - b - 1 = (a - b - 1 : ℤ) + 1 by omega,
    show (a : ℤ) - (b + 1) - 1 = (a - b - 1 : ℤ) - 1 by omega,
    zpow_add₀ hx', zpow_one]
  rw [zpow_sub₀ hx' ((a : ℤ) - b - 1) 1, zpow_one]
  have he : kernelFn x = 3 - x - 2 / x := by unfold kernelFn; field_simp; ring
  rw [he]; ring

private lemma moment_zero {a b n : ℕ} (h : a + b ≤ n) :
    ∃ A B : ℤ, (n.lcmUpto : ℝ) * moment 0 a b = A * log 2 + B ∧
      |(A : ℝ)| ≤ n.lcmUpto * (2 : ℝ) ^ b := by
  unfold moment integrand
  simp only [pow_zero, mul_one, intervalIntegral.integral_const_mul]
  by_cases hab : a = b
  · subst a
    refine ⟨n.lcmUpto * 2 ^ b, 0, ?_, ?_⟩
    · simp only [sub_self, zero_sub, zpow_neg_one,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2), div_one]
      push_cast; ring
    · push_cast; rw [abs_of_nonneg (by positivity)]
  have hj : ((a : ℤ) - b).natAbs ∈ Icc 1 n := by rw [mem_Icc]; omega
  have hd : (a : ℤ) - b ∣ (n.lcmUpto : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Finset.dvd_lcm (f := id) hj
  obtain ⟨c, hc⟩ := hd
  refine ⟨0, c * (2 ^ a - 2 ^ b), ?_, by simp⟩
  rw [integral_zpow (Or.inr ⟨by omega, by norm_num [Set.uIcc_of_le]⟩), sub_add_cancel,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, one_zpow]
  have hc' : (n.lcmUpto : ℝ) = (a - b : ℝ) * c := by exact_mod_cast hc
  have hne : (a : ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  rw [hc']
  push_cast
  rw [sub_add_cancel]
  field_simp
  ring

private lemma moment_integer (m a b n : ℕ) (h : m + a + b ≤ n) :
    ∃ A B : ℤ, (n.lcmUpto : ℝ) * moment m a b = A * log 2 + B ∧
      |(A : ℝ)| ≤ n.lcmUpto * (2 : ℝ) ^ b * 6 ^ m := by
  induction m generalizing a b with
  | zero => simpa only [pow_zero, mul_one] using moment_zero (a := a) (b := b) (n := n) (by omega)
  | succ m ih =>
    obtain ⟨A, B, h0, hb⟩ := ih a b (by omega)
    obtain ⟨C, D, h1, hc⟩ := ih (a + 1) b (by omega)
    obtain ⟨E, F, h2, he⟩ := ih a (b + 1) (by omega)
    refine ⟨3 * A - C - E, 3 * B - D - F, ?_, ?_⟩
    · rw [moment_step]
      push_cast
      linear_combination 3 * h0 - h1 - h2
    · rw [pow_succ] at he
      rw [pow_succ 6 m]
      push_cast
      rw [abs_le] at hb hc he ⊢
      constructor <;> linarith

private lemma moment_bounds (m : ℕ) :
    (1 / 12 : ℝ) ^ m / 6 ≤ moment m 0 0 ∧ moment m 0 0 ≤ (7 / 40 : ℝ) ^ m := by
  have he (x : ℝ) : integrand m 0 0 x = kernelFn x ^ m / x := by
    simp [integrand, div_eq_mul_inv]
  have hk (x : ℝ) (hl : 1 ≤ x) (hu : x ≤ 2) : 0 ≤ kernelFn x :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hint := integrand_int m 0 0
  unfold moment
  constructor
  · have hs : IntervalIntegrable (integrand m 0 0) volume (4 / 3) (5 / 3) := by
      apply hint.mono_set
      rw [Set.uIcc_of_le (by norm_num : (4 / 3 : ℝ) ≤ 5 / 3), Set.uIcc_of_le (by norm_num :
        (1 : ℝ) ≤ 2)]
      exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
    have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) 2)] integrand m 0 0 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      change 0 ≤ integrand m 0 0 x
      rw [he]
      exact div_nonneg (pow_nonneg (hk x hx.1.le hx.2) _) (by linarith [hx.1])
    apply le_trans _ (intervalIntegral.integral_mono_interval (by norm_num : (1 : ℝ) ≤ 4 / 3)
      (by norm_num : (4 / 3 : ℝ) ≤ 5 / 3) (by norm_num : (5 / 3 : ℝ) ≤ 2) hpos hint)
    calc
      _ = ∫ _ in (4 / 3 : ℝ)..5 / 3, (1 / 12 : ℝ) ^ m / 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hs
        intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hm : 1 / 12 ≤ kernelFn x := by
          rw [kernelFn, le_div_iff₀ hx']
          nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
        rw [he]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hm m)
          (by norm_num : (0 : ℝ) ≤ 2)).trans (div_le_div_of_nonneg_left
            (pow_nonneg (by linarith : 0 ≤ kernelFn x) m) hx' (by linarith [hx.2]))
  · calc
      _ ≤ ∫ _ in (1 : ℝ)..2, (7 / 40 : ℝ) ^ m := by
        apply intervalIntegral.integral_mono_on (by norm_num) hint intervalIntegrable_const
        intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hu : kernelFn x ≤ 7 / 40 := by
          rw [kernelFn, div_le_iff₀ hx']
          nlinarith [sq_nonneg (80 * x - 113)]
        rw [he]
        exact (div_le_self (pow_nonneg (hk x hx.1 hx.2) _) hx.1).trans
          (pow_le_pow_left₀ (hk x hx.1 hx.2) hu _)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma large_numerics (m : ℕ) (hm : 128 ≤ m) :
    72 * (32 * (m : ℝ)) ^ 2 * 72 ^ m < (65536 : ℝ) ^ m ∧
    100 * (m : ℝ) * (7 / 10) ^ m < 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (128 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_succ, pow_succ 72 m, pow_succ 65536 m, pow_succ (7 / 10 : ℝ) m]
    constructor
    · have h : (32 * ((m : ℝ) + 1)) ^ 2 ≤ 4 * (32 * (m : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℝ) - 128)]
      linarith only [ih.1, mul_le_mul_of_nonneg_right h (show 0 ≤ (72 : ℝ) ^ m by positivity),
        show 0 < (65536 : ℝ) ^ m by positivity]
    · linarith only [ih.2, mul_le_mul_of_nonneg_right hm'
        (show 0 ≤ (7 / 10 : ℝ) ^ m by positivity), show 0 < (7 / 10 : ℝ) ^ m by positivity]

private lemma large_bounds {t m : ℕ} (ht : 2048 ≤ t) (hm : m = t / 16) :
    6 ^ m * (12 * (t : ℝ) ^ 2 / 2 ^ t) < moment m 0 0 ∧
    (3 * (t : ℝ) + 1) * (m.lcmUpto * moment m 0 0) < 1 := by
  obtain ⟨h1, h2⟩ := large_numerics m (by omega)
  obtain ⟨hl, hu⟩ := moment_bounds m
  constructor
  · apply lt_of_lt_of_le _ hl
    have hpow : (65536 : ℝ) ^ m ≤ 2 ^ t := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : (t : ℝ) ≤ 32 * m := by exact_mod_cast (show t ≤ 32 * m by omega)
    have hlt : 72 * (t : ℝ) ^ 2 * 72 ^ m < 2 ^ t := by
      apply lt_of_le_of_lt _ (h1.trans_le hpow)
      gcongr
    rw [div_pow, one_pow, div_div, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [show (72 : ℝ) = 6 * 12 by norm_num, mul_pow] at hlt
    linarith only [hlt]
  · have hd : (m.lcmUpto : ℝ) ≤ 4 ^ m := by exact_mod_cast lcmUpto_le_four_pow m
    have hj : 0 ≤ moment m 0 0 := le_trans (by positivity) hl
    have hprod := mul_le_mul hd hu hj (by positivity)
    rw [← mul_pow, show (4 : ℝ) * (7 / 40) = 7 / 10 by norm_num] at hprod
    have hle : 3 * (t : ℝ) + 1 ≤ 100 * m := by exact_mod_cast (show 3 * t + 1 ≤ 100 * m by omega)
    exact lt_of_le_of_lt (mul_le_mul hle hprod (by positivity) (by positivity)) h2

-- The integer `A d + B M` has absolute value less than one, so it vanishes.
-- Positivity of the integral then contradicts the bound on the coefficient of `log 2`.
private lemma large_gap {t : ℕ} {M d : ℤ} (ht : 2048 ≤ t) (hm : |M| ≤ 3 * (t : ℤ))
    (hne : M ≠ 0 ∨ d ≠ 0) (hclose : |(M : ℝ) * log 2 - d| ≤ 12 * (t : ℝ) ^ 2 / 2 ^ t) :
    False := by
  let m := t / 16
  let J := moment m 0 0
  let D : ℝ := m.lcmUpto
  have hD : 0 < D := by unfold D; exact_mod_cast Nat.lcmUpto_pos m
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) (moment_bounds m).1
  obtain ⟨hl, hu⟩ := large_bounds ht (show m = _ from rfl)
  obtain ⟨A, B, hform, hA⟩ := moment_integer m 0 0 m (by omega)
  rw [pow_zero, mul_one] at hA
  have hprod : |(A : ℝ) * ((M : ℝ) * log 2 - d)| < D * J := by
    rw [abs_mul]
    apply (mul_le_mul hA hclose (abs_nonneg _) (by positivity)).trans_lt
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hl hD
  have he : |(M : ℝ) * (D * J) - ↑(A * d + B * M : ℤ)| < D * J := by
    change |(M : ℝ) * ((m.lcmUpto : ℝ) * moment m 0 0) - _| < _
    conv_lhs => rw [hform]
    push_cast
    convert hprod using 2
    ring
  have hm' : |(M : ℝ)| ≤ 3 * (t : ℝ) := by exact_mod_cast hm
  have hjp := mul_pos hD hJ
  have hx : |(M : ℝ) * (D * J)| + D * J < 1 := by
    rw [abs_mul, abs_of_pos hjp, ← add_one_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hm' 1) hjp.le).trans_lt hu
  have hz : A * d + B * M = 0 := by
    by_contra h
    have hg : (1 : ℝ) ≤ |↑(A * d + B * M : ℤ)| := by exact_mod_cast Int.one_le_abs h
    have hs := abs_sub_abs_le_abs_sub (↑(A * d + B * M : ℤ) : ℝ) ((M : ℝ) * (D * J))
    rw [abs_sub_comm] at hs
    linarith
  rw [hz, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hjp] at he
  have hm0 : M = 0 := by
    by_contra h
    exact he.not_ge (le_mul_of_one_le_left hjp.le (by exact_mod_cast Int.one_le_abs h))
  have hd : d ≠ 0 := hne.resolve_left (not_not.mpr hm0)
  rw [hm0, Int.cast_zero, zero_mul, zero_sub, abs_neg] at hclose
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h2 : 1 ≤ J := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6))
    (h1.trans hclose)).trans hl.le
  have h3 : 1 ≤ D := by unfold D; exact_mod_cast Nat.lcmUpto_pos m
  linarith [one_le_mul_of_one_le_of_one_le h3 h2, abs_nonneg ((M : ℝ) * (D * J))]

/-! ### Classification -/

private lemma exclude_large {k n : ℕ} (hk : 128 ≤ k) {F : ℤ → ℤ}
    (hz : ∀ i : ℤ, 2 - (k : ℤ) ≤ i → i < 1 → F i = 0) (ho : F 1 = 1)
    (hr : ∀ i : ℤ, 1 < i → F i = ∑ j ∈ range k, F (i - 1 - (j : ℤ)))
    (he : F n * ((k : ℤ) - 1) ^ 2 = 2 ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) :
    False := by
  let h := Nat.log 2 k
  have h7 : 7 ≤ h := Nat.le_log_of_pow_le (by norm_num) hk
  have hl : 8 * h ≤ k := by
    apply le_trans _ (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
    change 8 * h ≤ 2 ^ h
    clear_value h
    induction h, h7 using Nat.le_induction with
    | base => decide
    | succ h h7 ih => rw [pow_succ]; omega
  have hb := kGeneralizedFibonacci_discr_eq_index_bounds k (by omega) F hz ho hr n he
  obtain ⟨hnl, hnu⟩ := index_range hk rfl h7 hl hb
  have hn : 2 ≤ n := by nlinarith
  have hn' : n ≤ (k + 1) ^ 2 := by
    rw [sq]; exact hnu.le.trans (Nat.mul_le_mul_right _ (by omega))
  have hv := sequence_value (by omega : 2 ≤ k) hz ho hr n hn
  have he' := he
  rw [hv] at he'
  obtain ⟨t, M, ht, hH, hm, hm', hne, hi⟩ := shifted_index hk rfl h7 hl hnl hnu he'
  have hf := sequence_loss (by omega : 2 ≤ k) hz ho hr (n - 2)
  rw [show ((n - 2 : ℕ) : ℤ) + 2 = n by omega] at hf
  have hlog := logarithmic_equation hk hn hn' hi he hf
  have hk' : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have hH' : (2 : ℝ) ^ t ≤ 2 * k := by exact_mod_cast hH
  obtain ⟨hlo, hhi⟩ := log_trap hk' (by positivity) hH' hlog
  have hclose := near_dyadic (t := t) hk' (by positivity) hH' (by exact_mod_cast ht)
    (by exact_mod_cast hm) (by exact_mod_cast hm') hlo hhi
  have hmabs : |M| ≤ 3 * (t : ℤ) := abs_le.mpr ⟨by omega, hm'⟩
  by_cases ht' : t < 35
  · rw [← top_eq (by omega : 2 ≤ k)] at he'
    exact finite_trap ht ht' hk hmabs hne hi he' hclose hlo hhi (checked_interval ht ht')
  let d : ℤ := (k : ℤ) - ↑(2 ^ t : ℕ)
  have hd : M ≠ 0 ∨ d ≠ 0 := by unfold d; omega
  rw [show (k : ℝ) - 2 ^ t = d by unfold d; push_cast; rfl] at hclose
  by_cases ht'' : t < 2048
  · exact (medium_gap (by omega) ht'' hmabs hd).not_ge hclose
  · exact large_gap (by omega) hmabs hd hclose

/-- **When the absolute discriminant of a $k$-generalized Fibonacci polynomial is a
$k$-generalized Fibonacci number.** Let $k \ge 2$ be a natural number and let
$F : \mathbb{Z} \to \mathbb{Z}$ satisfy $F(n) = 0$ for every integer $n$ with
$2 - k \le n \le 0$, $F(1) = 1$, and $F(n) = F(n-1) + F(n-2) + \cdots + F(n-k)$ for every
integer $n \ge 2$, so that $F(n)$ for $n \ge 0$ is the $k$-generalized Fibonacci sequence. Then
the absolute value of the discriminant of the polynomial
$X^k - X^{k-1} - \cdots - X - 1 \in \mathbb{Z}[X]$ equals $F(n)$ for some natural number $n$ if
and only if $k = 2$ or $k = 3$.

For $k = 2$ the absolute value of the discriminant is $5 = F(5)$, and for $k = 3$ it is
$44 = F(8)$. The paper prints the target set as $\{F_n\}$; that it means the $k$-generalized
sequence follows from its Lemma 1 and from Batte and Luca's restatement of this theorem
(arXiv 2504.02514, Introduction). With the classical Fibonacci numbers the case $k = 3$ would
fail, since $44$ is not a Fibonacci number.

Source: Florian Luca, *On the Discriminant of the k-Generalized Fibonacci Polynomial, II*,
The Fibonacci Quarterly 62 (2024), no. 3, Theorem 1 (`fq-2024-luca02082024-thm-1`). -/
public theorem abs_discr_kGeneralizedFibonacciPolynomial_mem_iff (k : ℕ) (hk : 2 ≤ k)
    (F : ℤ → ℤ) (hFzero : ∀ n : ℤ, 2 - (k : ℤ) ≤ n → n < 1 → F n = 0) (hFone : F 1 = 1)
    (hFrec : ∀ n : ℤ, 1 < n → F n = ∑ i ∈ Finset.range k, F (n - 1 - (i : ℤ))) :
    (∃ n : ℕ, |(X ^ k - ∑ i ∈ Finset.range k, X ^ i : ℤ[X]).discr| = F n) ↔ k = 2 ∨ k = 3 := by
  have hd := discriminant_formula k hk
  constructor
  · rintro ⟨n, hn⟩
    rw [hn] at hd
    by_cases h4 : 4 ≤ k
    · by_cases h128 : 128 ≤ k
      · exact (exclude_large h128 hFzero hFone hFrec hd).elim
      · rw [← top_eq hk] at hd
        exact (exclude_small hk hFzero hFone hFrec h4 (by omega) n hd).elim
    · omega
  · have hne : ((k : ℤ) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
    rintro (rfl | rfl)
    · refine ⟨5, mul_right_cancel₀ hne ?_⟩
      rw [hd, sequence_value hk hFzero hFone hFrec 5 (by decide)]
      decide +kernel
    · refine ⟨8, mul_right_cancel₀ hne ?_⟩
      rw [hd, sequence_value hk hFzero hFone hFrec 8 (by decide)]
      decide +kernel

end MetaMathlibExt
