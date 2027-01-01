/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

section
namespace MetaMathlibExt

private lemma ballot_aux (n k : ℕ) (hk : k ≤ n) :
    ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) *
      (Nat.choose (2 * n) (n - k) : ℚ)
    = (Nat.choose (2 * n) (n - k) : ℚ) - (Nat.choose (2 * n) (n + k + 1) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (2 * n) (n + k))
  rw [Nat.choose_symm_of_eq_add (show 2 * n = n + k + (n - k) by omega),
    show 2 * n - (n + k) = n - k by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h
  push_cast at h
  field_simp
  linear_combination h

private lemma alt_vandermonde (j N m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * (Nat.choose (j + r) j : ℚ) *
      (Nat.choose N (m - r) : ℚ))
    = Ring.choose ((N : ℚ) - (j : ℚ) - 1) m := by
  rw [show (N : ℚ) - j - 1 = -((j : ℚ) + 1) + N by ring,
    Ring.add_choose_eq m (Commute.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one,
    show (j : ℚ) + 1 + r - 1 = ↑(j + r) by push_cast; ring,
    Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm_add]

/-- For `j < 2 * n` and any `m`, the alternating sum
`∑ k ∈ range (j + m + 1), (-1) ^ (k - j) * C(2n, j + m - k) * C(k, j)` equals `C(2n - j - 1, m)`.
The terms with `k < j` vanish; after the shift `k = j + r` this is `alt_vandermonde`. -/
private lemma alt_sum_choose_two_mul (n j m : ℕ) (hj : j < 2 * n) :
    (∑ k ∈ Finset.range (j + m + 1), (-1 : ℚ) ^ (k - j) *
      (Nat.choose (2 * n) (j + m - k) : ℚ) * (Nat.choose k j : ℚ))
    = ((Nat.choose (2 * n - j - 1) m : ℕ) : ℚ) := by
  rw [add_assoc j m 1, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range j), zero_add]
  · rw [← Ring.choose_natCast, Nat.cast_sub (by omega : 1 ≤ 2 * n - j), Nat.cast_sub hj.le,
      Nat.cast_one, ← alt_vandermonde]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.add_sub_cancel_left, Nat.add_sub_add_left, mul_right_comm]
  · intro k hk
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]

private lemma S1_eval (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k - j) *
      (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ))
    = ((Nat.choose (2 * n - j - 1) (n - j) : ℕ) : ℚ) := by
  have h := alt_sum_choose_two_mul n j (n - j) (by omega)
  rwa [Nat.add_sub_cancel' hj] at h

-- S2, diagonal case: sum is 0 when j = n
private lemma S2_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k - n) *
      (Nat.choose (2 * n) (n + k + 1) : ℚ) * (Nat.choose k n : ℚ)) = 0 := by
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : 2 * n < n + n + 1),
    Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]

-- S2, off-diagonal: equals C(2n-j-1, n-j-1) for j < n
private lemma S2_lt (n j : ℕ) (hj : j < n) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k - j) *
      (Nat.choose (2 * n) (n + k + 1) : ℚ) * (Nat.choose k j : ℚ))
    = ((Nat.choose (2 * n - j - 1) (n - j - 1) : ℕ) : ℚ) := by
  have h := alt_sum_choose_two_mul n j (n - j - 1) (by omega)
  rw [show j + (n - j - 1) = n - 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : 2 * n < n + n + 1),
    Nat.cast_zero, mul_zero, zero_mul, add_zero, ← h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [Nat.choose_symm_of_eq_add (show 2 * n = n + k + 1 + (n - 1 - k) by omega)]

-- Termwise equality between the two single-sum coefficients
private lemma second_termwise (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    ((k : ℚ) / (2 * (n : ℚ) - (k : ℚ))) * ((Nat.choose (2 * n - k) (n - k) : ℕ) : ℚ)
    = ((k : ℚ) / (n : ℚ)) * ((Nat.choose (2 * n - k - 1) (n - k) : ℕ) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq (2 * n - k - 1) (n - k))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n - k), show 2 * n - k - (n - k) = n by omega,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ 2 * n)] at h
  push_cast at h
  have hden : 2 * (n : ℚ) - k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 * n ≠ k))
  field_simp
  linear_combination -(k : ℚ) * h

-- Coefficient sum: inner sum over k collapses to the single-sum coefficient
private lemma coeff_sum (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (∑ k ∈ Finset.range (n + 1), ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) *
      (-1 : ℚ) ^ (k - j) * (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ))
    = ((j : ℚ) / (2 * (n : ℚ) - (j : ℚ))) * ((Nat.choose (2 * n - j) (n - j) : ℕ) : ℚ) := by
  trans (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k - j) *
      (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ)) -
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k - j) *
      (Nat.choose (2 * n) (n + k + 1) : ℚ) * (Nat.choose k j : ℚ)
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_comm _ ((-1 : ℚ) ^ (k - j)), mul_assoc ((-1 : ℚ) ^ (k - j)),
      ballot_aux n k (Finset.mem_range_succ_iff.mp hk), mul_sub, sub_mul]
  rw [S1_eval n j hn hj, second_termwise n j hn hj]
  rcases eq_or_lt_of_le hj with heq | hlt
  · subst j
    rw [S2_eq, sub_zero, div_self (by positivity), one_mul]
  · rw [S2_lt n j hlt, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (2 * n - j - 1) (n - j - 1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n - j), show 2 * n - j - 1 - (n - j - 1) = n by omega,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj] at h
    linear_combination h

-- First single-sum form as a standalone lemma
private lemma first_form (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j)
    (n : ℕ) (hn : 0 < n) :
    b n = ∑ k ∈ Finset.range (n + 1),
      ((k : ℚ) / (2 * (n : ℚ) - (k : ℚ))) * (Nat.choose (2 * n - k) (n - k) : ℚ) * a k := by
  rw [h n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, coeff_sum n j hn (Finset.mem_range_succ_iff.mp hj)]

-- Second single-sum form follows termwise from the first
private lemma second_form (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j)
    (n : ℕ) (hn : 0 < n) :
    b n = ∑ k ∈ Finset.range (n + 1),
      ((k : ℚ) / (n : ℚ)) * (Nat.choose (2 * n - k - 1) (n - k) : ℚ) * a k := by
  rw [first_form a b h n hn]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [second_termwise n k hn (Finset.mem_range_succ_iff.mp hk)]

private noncomputable def CatQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) PowerSeries.catalanSeries

private lemma CatQ_const : PowerSeries.constantCoeff CatQ = 1 := by
  rw [CatQ, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.catalanSeries_constantCoeff, map_one]

private lemma CatQ_eq : CatQ ^ 2 * PowerSeries.X + 1 = CatQ := by
  unfold CatQ
  have h := PowerSeries.catalanSeries_sq_mul_X_add_one
  apply_fun PowerSeries.map (Nat.castRingHom ℚ) at h
  simpa using h

private lemma CatQ_succ (j : ℕ) : CatQ ^ (j + 1) = CatQ ^ j + PowerSeries.X * CatQ ^ (j + 2) := by
  linear_combination -(CatQ ^ j) * CatQ_eq

private lemma fuss_step (j q : ℕ) :
    (((j + 1 : ℕ)) : ℚ) / (((j + 1 + 2 * (q + 1) : ℕ)) : ℚ) *
      ((Nat.choose (j + 1 + 2 * (q + 1)) (q + 1) : ℕ) : ℚ)
    = (((j : ℕ)) : ℚ) / (((j + 2 * (q + 1) : ℕ)) : ℚ) *
        ((Nat.choose (j + 2 * (q + 1)) (q + 1) : ℕ) : ℚ)
      + (((j + 2 : ℕ)) : ℚ) / (((j + 2 + 2 * q : ℕ)) : ℚ) *
        ((Nat.choose (j + 2 + 2 * q) q : ℕ) : ℚ) := by
  set N := j + 2 * (q + 1) with hN
  rw [show j + 1 + 2 * (q + 1) = N + 1 by omega, show j + 2 + 2 * q = N by omega]
  have hpos : 0 < N := by omega
  have hcast := congrArg (Nat.cast (R := ℚ)) hN
  -- Pascal's rule reduces the recurrence to the ratio of two adjacent binomial coefficients.
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq N q)
  rw [Nat.choose_succ_succ'] at h ⊢
  push_cast at h hcast ⊢
  field_simp
  linear_combination -2 * h + ((N.choose q : ℚ) + N.choose (q + 1)) * hcast

-- Coefficient of x^p in CatQ^j (Fuss-Catalan formula)
private lemma Cpow_coeff : ∀ (p j : ℕ), 0 < p ∨ 0 < j →
    PowerSeries.coeff p (CatQ ^ j)
    = ((j : ℚ) / ((j + 2 * p : ℕ) : ℚ)) * ((Nat.choose (j + 2 * p) p : ℕ) : ℚ) := by
  intro p
  induction p with
  | zero =>
    intro j hj
    have hj' : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [PowerSeries.coeff_zero_eq_constantCoeff, CatQ_const, div_self hj']
  | succ q ih =>
    intro j _
    induction j with
    | zero => simp [PowerSeries.coeff_one]
    | succ j ihj =>
      rw [CatQ_succ, map_add, PowerSeries.coeff_succ_X_mul, ihj (by omega),
        ih (j + 2) (by omega), fuss_step]

private noncomputable def CatF : PowerSeries ℚ := PowerSeries.X * CatQ
private noncomputable def CatG : PowerSeries ℚ := PowerSeries.X - PowerSeries.X ^ 2

private lemma CatF_subst : PowerSeries.HasSubst CatF :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [CatF])

private lemma CatG_subst : PowerSeries.HasSubst CatG :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [CatG])

private lemma CatG_coeff_one : PowerSeries.coeff 1 CatG = 1 := by
  simp [CatG, PowerSeries.coeff_X_pow]

-- Substituting F into G gives X (since F - F^2 = X via the Catalan equation)
private lemma subst_F_G : PowerSeries.subst CatF CatG = PowerSeries.X := by
  unfold CatG
  rw [PowerSeries.subst_sub CatF_subst, PowerSeries.subst_X CatF_subst,
    PowerSeries.subst_pow CatF_subst, PowerSeries.subst_X CatF_subst]
  unfold CatF
  linear_combination -(PowerSeries.X) * CatQ_eq

-- The other composition, via the compositional-inverse criterion
private lemma subst_G_F : PowerSeries.subst CatG CatF = PowerSeries.X :=
  PowerSeries.subst_eq_X_of_subst_eq_X CatG (by simp [CatG])
    (by rw [CatG_coeff_one]; exact isUnit_one) CatF_subst subst_F_G

private lemma Gpow_coeff (d n : ℕ) (hdn : d ≤ n) :
    PowerSeries.coeff n (CatG ^ d)
    = ((Nat.choose d (n - d) : ℕ) : ℚ) * (-1 : ℚ) ^ (n - d) := by
  have hG : CatG = PowerSeries.X * (1 - PowerSeries.X) := by unfold CatG; ring
  -- Rescale the polynomial (1 + X)^d by -1 to obtain (1 - X)^d.
  have h : ((1 - PowerSeries.X) ^ d : PowerSeries ℚ) =
      PowerSeries.rescale (-1 : ℚ) (↑((1 + Polynomial.X : Polynomial ℚ) ^ d)) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      map_pow, map_add, map_one, PowerSeries.rescale_neg_one_X, sub_eq_add_neg]
  rw [hG, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left hdn, h, PowerSeries.coeff_rescale,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, mul_comm]

/-- If `F = X * U` and `F` can be substituted, then the `n`-th coefficient of
`subst F (mk a)` is the finite sum `∑ d ∈ range (n + 1), a d * coeff n (F ^ d)`:
the terms with `d > n` vanish because `X ^ d` divides `F ^ d`. -/
private lemma coeff_subst_X_mul_eq_sum (F U : PowerSeries ℚ)
    (hF : F = PowerSeries.X * U) (hs : PowerSeries.HasSubst F) (a : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst F (PowerSeries.mk a))
    = ∑ d ∈ Finset.range (n + 1), a d * PowerSeries.coeff n (F ^ d) := by
  rw [PowerSeries.coeff_subst' hs]
  simp only [PowerSeries.coeff_mk, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  by_contra h
  have hdn : ¬ d ≤ n := fun hle => h (Finset.mem_range_succ_iff.mpr hle)
  apply Function.mem_support.mp hd
  rw [hF, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right hdn, mul_zero]

private lemma B_eq_subst (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j) :
    PowerSeries.mk b = PowerSeries.subst CatF (PowerSeries.mk a) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, coeff_subst_X_mul_eq_sum CatF CatQ rfl CatF_subst a n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Finset.sum_range_one] using h 0
  · rw [first_form a b h n hn]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := Finset.mem_range_succ_iff.mp hd
    rw [CatF, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left hdn,
      Cpow_coeff (n - d) d (by omega), show d + 2 * (n - d) = 2 * n - d by omega,
      Nat.cast_sub (by omega : d ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, mul_comm (a d)]

private lemma short_inv (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j)
    (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose k (n - k) : ℚ) * (-1 : ℚ) ^ (n - k) * b k := by
  have hA : a n = PowerSeries.coeff n (PowerSeries.subst CatG (PowerSeries.mk b)) := by
    rw [B_eq_subst a b h, PowerSeries.subst_comp_subst_apply CatF_subst CatG_subst,
      subst_G_F, PowerSeries.X_subst, PowerSeries.coeff_mk]
  have hG : CatG = PowerSeries.X * (1 - PowerSeries.X) := by unfold CatG; ring
  rw [hA, coeff_subst_X_mul_eq_sum CatG (1 - PowerSeries.X) hG CatG_subst b n]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Gpow_coeff d n (Finset.mem_range_succ_iff.mp hd), mul_comm (b d)]

private lemma long_inv (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j)
    (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n / 2 + 1),
      (Nat.choose (n - k) k : ℚ) * (-1 : ℚ) ^ k * b (n - k) := by
  rw [short_inv a b h n, ← Finset.sum_range_reflect]
  trans ∑ k ∈ Finset.range (n + 1),
    (Nat.choose (n - k) k : ℚ) * (-1 : ℚ) ^ k * b (n - k)
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk)]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hnk
    simp only [Finset.mem_range] at hnk
    simp [Nat.choose_eq_zero_of_lt (by omega : n - k < k)]

/-- **Barry's Catalan transform and its inverse.** Let $a, b \colon \mathbb{N} \to \mathbb{Q}$ be
sequences such that, for every $n \ge 0$,
$$b_n = \sum_{j=0}^{n} \sum_{k=0}^{n} \frac{2k+1}{n+k+1} (-1)^{k-j}
\binom{2n}{n-k} \binom{k}{j} a_j.$$
Then for every $n \ge 1$ both
$$b_n = \sum_{k=0}^{n} \frac{k}{2n-k} \binom{2n-k}{n-k} a_k$$
and
$$b_n = \sum_{k=0}^{n} \frac{k}{n} \binom{2n-k-1}{n-k} a_k$$
hold, and for every $n \ge 0$ both
$$a_n = \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} b_{n-k}$$
and
$$a_n = \sum_{k=0}^{n} (-1)^{n-k} \binom{k}{n-k} b_k$$
hold.

In the hypothesis, the terms with $j > k$ vanish because $\binom{k}{j} = 0$ there.

Proves `Wanted` entry `catalan_transform_pair`.

Source: Paul Barry, "A Catalan Transform and Related Transformations on
Integer Sequences", Journal of Integer Sequences 8 (2005), Article 05.4.5,
proposition lines 302--311,
<https://cs.uwaterloo.ca/journals/JIS/VOL8/Barry/barry84.tex>.
-/
theorem catalan_transform_pair (a b : ℕ → ℚ)
    (h : ∀ n, b n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((2 * (k : ℚ) + 1) / ((n : ℚ) + (k : ℚ) + 1)) * (-1 : ℚ) ^ (k - j) *
        (Nat.choose (2 * n) (n - k) : ℚ) * (Nat.choose k j : ℚ) * a j) :
    (∀ n, 0 < n → b n = ∑ k ∈ Finset.range (n + 1),
      ((k : ℚ) / (2 * (n : ℚ) - (k : ℚ))) * (Nat.choose (2 * n - k) (n - k) : ℚ) * a k) ∧
    (∀ n, 0 < n → b n = ∑ k ∈ Finset.range (n + 1),
      ((k : ℚ) / (n : ℚ)) * (Nat.choose (2 * n - k - 1) (n - k) : ℚ) * a k) ∧
    (∀ n, a n = ∑ k ∈ Finset.range (n / 2 + 1),
      (Nat.choose (n - k) k : ℚ) * (-1 : ℚ) ^ k * b (n - k)) ∧
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose k (n - k) : ℚ) * (-1 : ℚ) ^ (n - k) * b k) := by
  exact ⟨first_form a b h, second_form a b h, long_inv a b h, short_inv a b h⟩

end MetaMathlibExt
end
