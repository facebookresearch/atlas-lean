/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Differencing a sum on an integer interval

For natural numbers `M,B` with `B ≤ 2M`, extend a complex sequence on `[M,B)` by zero
and use integer shifts of length less than `H` with `1 ≤ H ≤ M`. For a real shift bound
`1 ≤ Q ≤ M`, assume the sequence has modulus at most one on the interval and each
correlation at an integer lag `1 ≤ h ≤ Q` has modulus at most `AM/h` or `DM/Q`, with
`A,D ≥ 0`. Summing these bounds gives the harmonic estimate.
-/

namespace MetaMathlibExt

open Finset Complex
open scoped ComplexConjugate

private lemma sum_shift_sq (N H : ℕ) (v : ℕ → ℂ) :
    ‖∑ n ∈ range N, ∑ i ∈ range H, v (i + n)‖ ^ 2 ≤
      N * ∑ i ∈ range H, ∑ j ∈ range H,
        ‖∑ n ∈ range N, v (i + n) * conj (v (j + n))‖ := by
  let w n := ∑ i ∈ range H, v (i + n)
  have hv (n : ℕ) : ‖w n‖ ^ 2 = ∑ i ∈ range H, ∑ j ∈ range H,
      (v (i + n) * conj (v (j + n))).re := by
    rw [Complex.sq_norm, ← ofReal_re (normSq _), ← mul_conj]
    simp only [w, map_sum, sum_mul_sum, re_sum]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun n => ‖w n‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  apply h.trans
  simp_rw [hv]
  rw [sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact sum_le_sum fun j _ => by rw [← re_sum]; exact re_le_norm _

private lemma lag_row {H i : ℕ} (R : ℕ → ℝ)
    (hR : ∀ h, 0 ≤ R h) :
    (∑ j ∈ range H, if i ≤ j then R (j - i) else 0) ≤ ∑ h ∈ range H, R h := by
  rw [← sum_filter]
  apply sum_le_sum_of_injOn (fun j => j - i)
  · simp only [Set.InjOn, mem_coe, mem_filter, mem_range]
    intros
    omega
  · intro h hh
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hh
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hj).1))
  · exact fun _ _ => le_rfl
  · exact fun h _ _ => hR h

private lemma lag_sum (H : ℕ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℝ) (hR : ∀ h, 0 ≤ R h)
    (hs : ∀ i j, A i j = A j i)
    (hb : ∀ i ∈ range H, ∀ j ∈ range H, i ≤ j → A i j ≤ R (j - i)) :
    ∑ i ∈ range H, ∑ j ∈ range H, A i j ≤ 2 * H * ∑ h ∈ range H, R h := by
  let B (i j : ℕ) := if i ≤ j then R (j - i) else 0
  have h : ∑ i ∈ range H, ∑ j ∈ range H, B i j ≤ H * ∑ h ∈ range H, R h := by
    simpa using sum_le_sum (s := range H) fun i _ => lag_row (H := H) (i := i) R hR
  calc
    _ ≤ ∑ i ∈ range H, ∑ j ∈ range H, (B i j + B j i) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rcases le_total i j with hij | hji
      · rw [show B i j = R (j - i) from ite_eq_left hij]
        exact (hb i hi j hj hij).trans (le_add_of_nonneg_right (by
          unfold B; split <;> simp [hR]))
      · rw [hs, show B j i = R (i - j) from ite_eq_left hji]
        exact (hb j hj i hi hji).trans (le_add_of_nonneg_left (by
          unfold B; split <;> simp [hR]))
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => B j i), mul_assoc, two_mul]
      exact add_le_add h h

private lemma sum_shift_support {M B i : ℕ} (hi : i ≤ M) (hB : B ≤ 2 * M)
    (v : ℕ → ℂ) (hz : ∀ n, n ∉ Ico M B → v n = 0) :
    ∑ n ∈ range (2 * M), v (i + n) = ∑ n ∈ Ico M B, v n := by
  rw [← Nat.Ico_zero_eq_range, sum_Ico_add]
  exact (sum_subset (by intro x hx; simp only [mem_Ico] at *; omega) (fun n _ => hz n)).symm

/-- **Finite van der Corput inequality.** For natural numbers $1≤H≤M$ and $B≤2M$, the square of the
modulus of the sum of a complex sequence on $[M,B)$, multiplied by $H$, is at most
$4M$ times the sum of the absolute correlations for lags $0,\ldots,H-1$. At each lag
only pairs of indices belonging to the interval enter the correlation. -/
public theorem norm_sum_Ico_sq_mul_le_correlations {M B H : ℕ} (hB : B ≤ 2 * M)
    (hH : 0 < H) (hHM : H ≤ M) (u : ℕ → ℂ) :
    ‖∑ n ∈ Ico M B, u n‖ ^ 2 * H ≤
      4 * M * ∑ h ∈ range H, ‖∑ n ∈ Ico M (B - h), u n * conj (u (n + h))‖ := by
  let v (n : ℕ) := if n ∈ Ico M B then u n else 0
  let R (h : ℕ) := ‖∑ n ∈ Ico M (B - h), u n * conj (u (n + h))‖
  let A (i j : ℕ) := ‖∑ n ∈ range (2 * M), v (i + n) * conj (v (j + n))‖
  have hs (i j : ℕ) : A i j = A j i := by
    unfold A
    rw [← norm_conj]
    simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  have hb (i : ℕ) (hi : i ∈ range H) (j : ℕ) (_ : j ∈ range H) (h : i ≤ j) :
      A i j ≤ R (j - i) := by
    have he : ∀ n, j + n = i + n + (j - i) := by intro; omega
    simp only [A, he]
    have hi' := (mem_range.mp hi).le.trans hHM
    rw [sum_shift_support (B := B - (j - i)) hi' ((Nat.sub_le _ _).trans hB)
      (fun n => v n * conj (v (n + (j - i)))) (by
        intro n hn
        by_cases hv : n ∈ Ico M B
        · have : n + (j - i) ∉ Ico M B := by simp only [mem_Ico] at hv hn ⊢; omega
          simp only [v, ite_eq_right this, map_zero, mul_zero]
        · simp only [v, ite_eq_right hv, zero_mul])]
    exact le_of_eq (congrArg norm (sum_congr rfl fun n hn => by
      have ha : n ∈ Ico M B := by simp only [mem_Ico] at hn ⊢; omega
      have ha' : n + (j - i) ∈ Ico M B := by simp only [mem_Ico] at hn ⊢; omega
      simp only [v, ite_eq_left ha, ite_eq_left ha']))
  have ht (i : ℕ) (hi : i ∈ range H) :
      ∑ n ∈ range (2 * M), v (i + n) = ∑ n ∈ Ico M B, u n := by
    rw [sum_shift_support ((mem_range.mp hi).le.trans hHM) hB v (by
      intro n hn; exact ite_eq_right hn)]
    exact sum_congr rfl fun n hn => ite_eq_left hn
  have he := (sum_shift_sq (2 * M) H v).trans (mul_le_mul_of_nonneg_left
    (lag_sum H A R (fun _ => norm_nonneg _) hs hb) (Nat.cast_nonneg _))
  rw [sum_comm, sum_congr rfl ht, sum_const, card_range, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, mul_pow, Nat.cast_mul, Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hH : (0 : ℝ) < H)
  unfold R at he
  linarith only [he]

/-- **Differencing with a harmonic bound on short correlations.** Let $M,B$ be natural
numbers with $B≤2M$ and $Q$ real with $1≤Q≤M$. Suppose a complex sequence satisfies
$|u(n)|≤1$ on $[M,B)$, and at each positive integer lag $h≤Q$ the
absolute correlation there is at most either $AM/h$ or $DM/Q$, for $A,D≥0$.
Then $Q$ times the squared modulus of the sum is at most $8M^2(1+A(1+\log M)+D)$. -/
public theorem norm_sum_Ico_sq_le_of_lag_bounds {M B : ℕ} (hB : B ≤ 2 * M)
    {Q A D : ℝ} (hQ : 1 ≤ Q) (hQM : Q ≤ M) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (u : ℕ → ℂ) (hu : ∀ n ∈ Ico M B, ‖u n‖ ≤ 1)
    (h : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ Q →
      ‖∑ n ∈ Ico M (B - j), u n * conj (u (n + j))‖ * j ≤ A * M ∨
      ‖∑ n ∈ Ico M (B - j), u n * conj (u (n + j))‖ * Q ≤ D * M) :
    ‖∑ n ∈ Ico M B, u n‖ ^ 2 * Q ≤ 8 * (M : ℝ) ^ 2 * (1 + A * (1 + Real.log M) + D) := by
  let H := ⌊Q⌋₊
  have hH : 1 ≤ H := Nat.floor_pos.mpr hQ
  have h₀ := zero_lt_one.trans_le hQ
  have h₁ : (H : ℝ) ≤ Q := Nat.floor_le h₀.le
  have h₂ : H ≤ M := Nat.cast_le.mp (h₁.trans hQM)
  let R (j : ℕ) := ‖∑ n ∈ Ico M (B - j), u n * conj (u (n + j))‖
  have hr : R 0 ≤ M := by
    simp only [R, Nat.sub_zero, Nat.add_zero]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ Ico M B, (1 : ℝ) := sum_le_sum fun n hn => by
        rw [norm_mul, norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hu n hn)).trans (hu n hn)
      _ ≤ M := by simpa using (show B - M ≤ M by omega)
  have hl : ∑ j ∈ Icc 1 H, (j : ℝ)⁻¹ ≤ 1 + Real.log M := by
    have hL := harmonic_le_one_add_log M
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hL
    exact le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h₂)
      (by intros; positivity)) hL
  have hsum : ∑ j ∈ Ico 1 H, R j ≤ A * M * (1 + Real.log M) + D * M := by
    calc
      _ ≤ ∑ j ∈ Icc 1 H, R j := sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
        fun _ _ _ => norm_nonneg _
      _ ≤ ∑ j ∈ Icc 1 H, (A * M * (j : ℝ)⁻¹ + D * M / Q) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj₀, hj₁⟩ := mem_Icc.mp hj
        rcases h j hj₀ ((Nat.cast_le.mpr hj₁).trans h₁) with ha | hd
        · rw [← div_eq_mul_inv]
          exact le_add_of_le_of_nonneg ((le_div_iff₀ (by exact_mod_cast hj₀ : 0 < (j : ℝ))).mpr ha)
            (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ h₀).mpr hd)
      _ ≤ _ := by
        rw [sum_add_distrib, ← Finset.mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
        refine add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) ?_
        rw [← mul_div_assoc, div_le_iff₀ h₀, mul_comm (H : ℝ)]
        gcongr
  have ht := norm_sum_Ico_sq_mul_le_correlations hB hH h₂ u
  change _ ≤ 4 * (M : ℝ) * ∑ j ∈ range H, R j at ht
  rw [← sum_range_add_sum_Ico R hH, sum_range_one] at ht
  have hQH : Q ≤ 2 * (H : ℝ) := by
    have h₃ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
    linarith [show Q < (H : ℝ) + 1 from Nat.lt_floor_add_one _]
  calc
    _ ≤ ‖∑ n ∈ Ico M B, u n‖ ^ 2 * (2 * H) := by gcongr
    _ ≤ 2 * (4 * M * (M + (A * M * (1 + Real.log M) + D * M))) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hr hsum) (by positivity))) (by norm_num)
    _ = _ := by ring

end MetaMathlibExt
