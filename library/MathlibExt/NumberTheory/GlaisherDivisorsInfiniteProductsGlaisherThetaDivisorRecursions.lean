/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
import MathlibExt.NumberTheory.GlaisherPowerRecursion
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Theta recursions for Glaisher's divisors

For each positive index, the square and triangular theta series give six recursions
for the ordinary and parity-weighted divisor sums.

## References

* [H. S. Bal and G. Bhatnagar, *Glaisher's Divisors and Infinite Products*
  (Theorem 14, p. 11)][balBhatnagar2024glaisher].
-/

open Finset PowerSeries
open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

local notation "σ₁" m:max => ((σ 1 m : ℕ) : ℤ)
local notation "σdiv" k:max m:max => (if k ∣ m then ((σ 1 (m / k) : ℕ) : ℤ) else 0)
local notation "dD" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ)
local notation "dF" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ)
local notation "σbar₃" m:max => ∑ d ∈ Nat.divisors m with Odd (m / d), (d : ℤ) ^ 3
local notation "σtilde₃" m:max => ∑ d ∈ Nat.divisors m, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ 3

namespace ThetaDivisor

private def Rec (a s : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (n : ℤ) * a n = ∑ i ∈ Icc 1 n, s i * a (n - i)

private def wt (a : ℕ → ℤ) (n : ℕ) := (n : ℤ) * a n

private lemma convolution (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk a * PowerSeries.mk b) =
      a 0 * b n + ∑ i ∈ Icc 1 n, a i * b (n - i) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  simp only [coeff_mk, Nat.sub_zero]

-- Convert the power recursion into a series-divisor recursion by cancelling the base series
-- from A · wt(B) = k · wt(A) · B.
private lemma transfer {a s b : ℕ → ℤ} (k : ℤ) (ha : a 0 = 1) (hs : s 0 = 0)
    (h : Rec a s) (hb : ∀ n : ℕ, (n : ℤ) * b n = ∑ i ∈ Icc 1 n,
      ((k + 1) * i - n) * a i * b (n - i)) (n : ℕ) :
    (n : ℤ) * b n = k * ∑ i ∈ Icc 1 n, s i * b (n - i) := by
  have hd : PowerSeries.mk (wt a) = PowerSeries.mk s * PowerSeries.mk a := by
    ext m
    simpa only [coeff_mk, convolution, hs, zero_mul, zero_add, wt] using h m
  have hw : PowerSeries.mk a * PowerSeries.mk (wt b) =
      C k * (PowerSeries.mk (wt a) * PowerSeries.mk b) := by
    ext m
    rw [coeff_C_mul, convolution, convolution]
    simp only [wt, ha, one_mul, Nat.cast_zero, zero_mul, zero_add]
    rw [hb m, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (mem_Icc.mp hi).2]
    ring
  have ha' : PowerSeries.mk a ≠ 0 := by
    intro hz
    simpa [ha] using congrArg (coeff 0) hz
  have he : PowerSeries.mk (wt b) = C k * (PowerSeries.mk s * PowerSeries.mk b) := by
    apply mul_left_cancel₀ ha'
    rw [hw, hd]
    ring
  simpa only [coeff_mk, coeff_C_mul, convolution, hs, zero_mul, zero_add, wt] using
    congrArg (coeff n) he

private def tri (j : ℕ) := j * (j + 1) / 2

private lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (j + 1))
  unfold tri
  nlinarith

private noncomputable def t (n : ℕ) : ℤ := Set.ncard {j : ℕ | tri j = n}
private noncomputable def r (n : ℕ) : ℤ := Set.ncard {j : ℤ | j ^ 2 = (n : ℤ)}

open Classical in
private lemma t_eq (n : ℕ) : t n = if ∃ j, tri j = n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    simp [t, tri_strict.injective.eq_iff]
  · have he : {j | tri j = n} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ h ⟨j, hj⟩
    simp [t, he]

private lemma r_zero : r 0 = 1 := by simp [r]

private lemma r_eq (n : ℕ) (hn : 0 < n) : r n = if IsSquare n then 2 else 0 :=
  (coeff_squareThetaSeries_eq_ncard n).symm.trans (coeff_squareThetaSeries_of_pos n hn)

-- Sum over the image of a strictly increasing sequence rather than over its zero coefficients.
private lemma sparse {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0)
    {a : ℕ → ℤ} {c : ℤ} (ha : ∀ i, 0 < i → ∀ j, f j = i → a i = c)
    (hz : ∀ i, 0 < i → (¬ ∃ j, f j = i) → a i = 0)
    (g : ℕ → ℤ) (n N : ℕ) (hle : n ≤ N) :
    ∑ i ∈ Icc 1 n, a i * g i =
      ∑ j ∈ Icc 1 N, if f j ≤ n then c * g (f j) else 0 := by
  rw [← sum_filter]
  symm
  apply sum_of_injOn f hf.injective.injOn
  · intro j hj
    obtain ⟨hj, hfj⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1.trans (hf.id_le j), hfj⟩
  · intro i hi hout
    rw [hz i (mem_Icc.mp hi).1, zero_mul]
    rintro ⟨j, rfl⟩
    obtain ⟨hpos, hub⟩ := mem_Icc.mp hi
    have hj : j ≠ 0 := by rintro rfl; omega
    exact hout ⟨j, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hj, (hf.id_le j).trans (hub.trans hle)⟩, hub⟩, rfl⟩
  · intro j hj
    rw [ha (f j) ((mem_Icc.mp (mem_filter.mp hj).1).1.trans (hf.id_le j)) j rfl]

private lemma sum_r (g : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, r i * g i =
      ∑ j ∈ Icc 1 n, if j ^ 2 ≤ n then 2 * g (j ^ 2) else 0 := by
  have hsq : StrictMono (fun j : ℕ ↦ j ^ 2) := fun _ _ h ↦ Nat.pow_lt_pow_left h (by decide)
  apply sparse hsq (by decide) _ _ g n n le_rfl
  · rintro _ hi j rfl
    rw [r_eq _ hi, ite_eq_left ⟨j, sq j⟩]
  · intro i hi h
    rw [r_eq i hi, ite_eq_right]
    rintro ⟨j, rfl⟩
    exact h ⟨j, sq j⟩

private lemma sum_t (g : ℕ → ℤ) (n N : ℕ) (hle : n ≤ N) :
    ∑ i ∈ Icc 1 n, t i * g i =
      ∑ j ∈ Icc 1 N, if tri j ≤ n then g (tri j) else 0 := by
  classical
  simpa only [one_mul] using sparse (a := t) (c := 1) tri_strict rfl
    (fun i _ j hj ↦ by rw [t_eq i, ite_eq_left ⟨j, hj⟩])
    (fun i _ h ↦ by rw [t_eq i, ite_eq_right h]) g n N hle

private def D (n : ℕ) : ℤ := dD n
private def F (n : ℕ) : ℤ := dF n
private def S (n : ℕ) := (σ₁ n) - 4 * σdiv 4 n
private def bar (n : ℕ) : ℤ := σbar₃ n
private def tilde (n : ℕ) : ℤ := σtilde₃ n
private def signed (n : ℕ) := (-1 : ℤ) ^ n

private lemma signed_sq (j : ℕ) : signed (j ^ 2) = signed j :=
  neg_one_pow_congr (by simp [sq, Nat.even_mul])

private lemma signed_pred (n : ℕ) (hn : 0 < n) : signed n = -((-1 : ℤ) ^ (n - 1)) := by
  unfold signed
  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_neg_one]

private lemma tri_rec : Rec t F := fun n ↦
  (glaisher_divisors_series_divisor_recurrences n).2.2.2.2.2.2.1

private lemma sq_rec : Rec r (fun i ↦ (-1) ^ (i + 1) * 2 * D i) := fun n ↦
  (glaisher_divisors_series_divisor_recurrences n).2.2.2.2.2.1

private lemma alt_rec : Rec (fun i ↦ signed i * r i) (fun i ↦ -2 * D i) := by
  intro n
  have h := (series_divisor_calculus (PowerSeries.mk r) (fun i ↦ (-1) ^ (i + 1) * 2 * D i)
    (fun m ↦ by simpa only [coeff_mk] using sq_rec m)).2.1 n
  have hs (j : ℕ) : (-1 : ℤ) ^ j * ((-1) ^ (j + 1) * 2 * D j) = -2 * D j := by
    simp [pow_succ, ← mul_assoc, ← mul_pow]
  simpa only [coeff_rescale, coeff_mk, signed, hs] using h

-- Commutativity puts the sparsely supported factor on the indexing side of the convolution.
private lemma reverse_rec {a s : ℕ → ℤ} (h : Rec a s) (h0 : s 0 = 0) (n : ℕ) :
    (n : ℤ) * a n = a 0 * s n + ∑ i ∈ Icc 1 n, a i * s (n - i) := by
  have he := congrArg (coeff n) (mul_comm (PowerSeries.mk s) (PowerSeries.mk a))
  simpa only [convolution, h0, zero_mul, zero_add, ← h n] using he

private lemma square_shift (n : ℕ) (hn : 0 < n) :
    D n + 2 * ∑ j ∈ Icc 1 n, signed j * D (n - j ^ 2) =
      if IsSquare n then (-1) ^ (n - 1) * (n : ℤ) else 0 := by
  have h := reverse_rec alt_rec (by simp [D]) n
  have hs : (∑ i ∈ Icc 1 n, signed i * r i * (-2 * D (n - i))) =
      -4 * ∑ j ∈ Icc 1 n, signed j * D (n - j ^ 2) := by
    trans ∑ i ∈ Icc 1 n, r i * (signed i * (-2 * D (n - i)))
    · exact sum_congr rfl fun _ _ ↦ by ring
    rw [sum_r (fun i ↦ signed i * (-2 * D (n - i))), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [signed_sq]
    split_ifs with hj
    · ring
    · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j ^ 2), D]
  rw [hs, r_zero, r_eq n hn, signed_pred n hn] at h
  rw [show signed 0 = 1 from rfl, one_mul, one_mul] at h
  split_ifs at h ⊢ <;> linarith only [h]

open Classical in
private lemma triangular_shift (n : ℕ) :
    ∑ j ∈ range (n + 1), F (n - tri j) = if ∃ j, tri j = n then (n : ℤ) else 0 := by
  have h := reverse_rec tri_rec (by simp [F]) n
  rw [sum_t (fun i ↦ F (n - i)) n n le_rfl, t_eq, t_eq] at h
  rw [sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  have he (j : ℕ) : (if tri j ≤ n then F (n - tri j) else 0) = F (n - tri j) := by
    split_ifs with hj
    · rfl
    · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ tri j), F]
  simp only [he, ite_eq_left (show ∃ j, tri j = 0 from ⟨0, rfl⟩), one_mul] at h
  change F (n - 0) + _ = _
  rw [Nat.sub_zero, ← h]
  split_ifs <;> ring

-- Apply the transfer identity to a triangular recurrence written only at triangular shifts.
private lemma triangular_transfer (k : ℤ) (b : ℕ → ℤ) (N : ℕ → ℕ) (hN : ∀ n, n ≤ N n)
    (hb : ∀ n : ℕ, 0 < n → (n : ℤ) * b n = ∑ j ∈ Icc 1 (N n),
      if tri j ≤ n then ((k + 1) * tri j - n) * b (n - tri j) else 0) (n : ℕ) :
    (n : ℤ) * b n = k * ∑ j ∈ Icc 1 n, F j * b (n - j) := by
  classical
  apply transfer k (a := t) (by simp [t_eq, show ∃ j, tri j = 0 from ⟨0, rfl⟩])
    (by simp [F]) tri_rec _ n
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [hb m hm, ← sum_t (fun i ↦ ((k + 1) * i - m) * b (m - i)) m (N m) (hN m)]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma triangular_four (n : ℕ) : 4 * ∑ j ∈ Icc 1 n, F j * σ₁ (2 * n + 1 - 2 * j) =
    (n : ℤ) * σ₁ (2 * n + 1) := by
  have h := triangular_transfer 4 (fun i ↦ σ₁ (2 * i + 1)) id (fun _ ↦ le_rfl) (by
    intro m hm
    have ht := (glaisher_power_recursion_divisor_identities m hm).1
    have he : 2 * (∑ j ∈ Icc 1 (id m), if tri j ≤ m then
        (((4 : ℤ) + 1) * tri j - m) * σ₁ (2 * (m - tri j) + 1) else 0) =
        ∑ j ∈ Icc 1 m, (5 * (j : ℤ) * (j + 1) - 2 * m) * σ₁ (2 * m + 1 - j * (j + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hj : 2 * tri j = j * (j + 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
      split_ifs with hle
      · rw [show 2 * m + 1 - j * (j + 1) = 2 * (m - tri j) + 1 by omega]
        have hz : 2 * (tri j : ℤ) = j * ((j : ℤ) + 1) := by exact_mod_cast hj
        linear_combination 5 * (σ₁ (2 * (m - tri j) + 1)) * hz
      · simp [show 2 * m + 1 - j * (j + 1) = 0 by omega]
    linarith only [ht, he]) n
  rw [h]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [show 2 * n + 1 - 2 * j = 2 * (n - j) + 1 by
    have := (mem_Icc.mp hj).2; omega]

private lemma triangular_eight (n : ℕ) : 8 * ∑ j ∈ Icc 1 n, F j * bar (n + 1 - j) =
    (n : ℤ) * bar (n + 1) := by
  have h := triangular_transfer 8 (fun i ↦ bar (i + 1)) (· + 1) (fun _ ↦ by omega) (by
    intro m hm
    have ht := (glaisher_power_recursion_divisor_identities m hm).2.2.1
    rw [show (m : ℤ) * bar (m + 1) = _ from ht]
    refine sum_congr rfl fun j _ ↦ ?_
    change (9 * (tri j : ℤ) - m) * bar (m + 1 - tri j) = _
    split_ifs with hj
    · rw [show m + 1 - tri j = m - tri j + 1 by omega]; rfl
    · simp [show m + 1 - tri j = 0 by omega, bar]) n
  rw [h]
  congr 1
  exact sum_congr rfl fun j hj ↦ by
    rw [show n + 1 - j = n - j + 1 by have := (mem_Icc.mp hj).2; omega]

private def withConstant (c : ℤ) (b : ℕ → ℤ) (i : ℕ) := (if i = 0 then 1 else 0) + c * b i

private lemma sum_withConstant (c : ℤ) (b g : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Icc 1 n, g i * withConstant c b (n - i) =
      g n + c * ∑ i ∈ Icc 1 n, g i * b (n - i) := by
  simp only [withConstant, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_eq_single_of_mem n (mem_Icc.mpr ⟨hn, le_rfl⟩)]
    · simp
    · intro i hi hin
      simp [Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (mem_Icc.mp hi).2 hin)]
  · exact sum_congr rfl fun _ _ ↦ by ring

-- A square-theta power has a constant term in addition to its divisor-sum coefficients.
private lemma square_transfer (w s b : ℕ → ℤ) (k c : ℤ) (hw : w 0 = 1) (hs : s 0 = 0)
    (hz : b 0 = 0) (ha : Rec (fun i ↦ w i * r i) s)
    (hb : ∀ m : ℕ, 0 < m → c * ((m : ℤ) * b m - 2 * ∑ j ∈ Icc 1 m,
      w (j ^ 2) * ((k + 1) * (j : ℤ) ^ 2 - m) * b (m - j ^ 2)) = k * m * (w m * r m))
    (n : ℕ) (hn : 0 < n) :
    c * ((n : ℤ) * b n) = k * (s n + c * ∑ i ∈ Ioo 0 n, s i * b (n - i)) := by
  have ht := transfer (b := withConstant c b) k (by simp [hw, r_zero]) hs ha (by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    let g (i : ℕ) := ((k + 1) * i - m) * (w i * r i)
    change (m : ℤ) * withConstant c b m = ∑ i ∈ Icc 1 m, g i * withConstant c b (m - i)
    rw [sum_withConstant _ _ _ _ hm, withConstant, ite_eq_right hm.ne', zero_add]
    have he : ∑ i ∈ Icc 1 m, g i * b (m - i) = 2 * ∑ j ∈ Icc 1 m,
        w (j ^ 2) * ((k + 1) * (j : ℤ) ^ 2 - m) * b (m - j ^ 2) := by
      let u (i : ℕ) := w i * ((k + 1) * i - m) * b (m - i)
      trans ∑ i ∈ Icc 1 m, r i * u i
      · exact sum_congr rfl fun i _ ↦ by dsimp [u, g]; ring
      rw [sum_r, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [u]
      split_ifs with hj
      · rw [Nat.cast_pow]
      · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ j ^ 2), hz]
    rw [he]
    dsimp only [g]
    linear_combination hb m hm) n
  rw [sum_withConstant _ _ _ _ hn, withConstant, ite_eq_right hn.ne', zero_add] at ht
  have hI : Icc 1 n = insert n (Ioo 0 n) := by ext; simp; omega
  rw [hI, sum_insert (by simp), Nat.sub_self, hz, mul_zero, zero_add] at ht
  linear_combination ht

private lemma square_four (n : ℕ) (hn : 0 < n) :
    8 * ∑ j ∈ Ioo 0 n, (-1) ^ (j + 1) * D j * S (n - j) =
      (n : ℤ) * S n + (-1) ^ n * D n := by
  let s (i : ℕ) := (-1 : ℤ) ^ (i + 1) * 2 * D i
  have h := square_transfer (fun _ ↦ 1) s S 4 8 rfl (by simp [s, D]) (by simp [S])
    (by simpa only [one_mul] using sq_rec) (by
      intro m hm
      have hp := (glaisher_power_recursion_divisor_identities m hm).2.1
      change (m : ℤ) * S m - 2 * ∑ j ∈ Icc 1 m, (5 * (j : ℤ) ^ 2 - m) * S (m - j ^ 2) =
        (if IsSquare m then (m : ℤ) else 0) at hp
      norm_num only [Int.reduceAdd, one_mul, r_eq m hm]
      split_ifs at hp ⊢ <;> linarith only [hp]) n hn
  have he : (∑ j ∈ Ioo 0 n, s j * S (n - j)) =
      2 * ∑ j ∈ Ioo 0 n, (-1) ^ (j + 1) * D j * S (n - j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by dsimp [s]; ring
  rw [he, show s n = -2 * (-1) ^ n * D n by dsimp only [s]; rw [pow_succ]; ring] at h
  linarith only [h]

private lemma square_eight (n : ℕ) (hn : 0 < n) :
    16 * ∑ j ∈ Ioo 0 n, D j * tilde (n - j) = D n - (n : ℤ) * tilde n := by
  have h := square_transfer signed (fun j ↦ -2 * D j) tilde 8 (-16) rfl
    (by simp [D]) (by simp [tilde]) alt_rec (by
      intro m hm
      have hp := (glaisher_power_recursion_divisor_identities m hm).2.2.2.1
      change (m : ℤ) * tilde m - 2 * ∑ j ∈ Icc 1 m,
        (-1) ^ j * (9 * (j : ℤ) ^ 2 - m) * tilde (m - j ^ 2) =
        (if IsSquare m then (-1) ^ (m - 1) * (m : ℤ) else 0) at hp
      simp only [signed_sq, signed_pred m hm, r_eq m hm, show (8 : ℤ) + 1 = 9 from rfl]
      simp only [signed]
      split_ifs at hp ⊢ <;> linarith only [hp]) n hn
  have he : (∑ j ∈ Ioo 0 n, -2 * D j * tilde (n - j)) =
      -2 * ∑ j ∈ Ioo 0 n, D j * tilde (n - j) := by simp only [mul_sum, mul_assoc]
  rw [he] at h
  linarith only [h]

end ThetaDivisor

open Classical in
/-- **Six recursions for Glaisher's divisor functions from the theta functions.** Let $n \ge 1$
be a natural number. Write $\sigma(m)$ for the sum of the positive divisors of $m$, $d_D(m)$ for
the sum of the divisors $d$ of $m$ with $m/d$ odd, $d_F(m) = \sum_{d \mid m} (-1)^{d-1} d$,
$\bar\sigma_3(m) = \sum_{d \mid m,\ m/d \text{ odd}} d^3$,
$\tilde\sigma_3(m) = \sum_{d \mid m} (-1)^{d-1} d^3$ and $S(m) = \sigma(m) - 4\sigma(m/4)$, where
$\sigma(m/4) = 0$ unless $4 \mid m$; all of these are $0$ at every integer $m \le 0$. Then
$d_D(n) + 2\sum_{j=1}^{n} (-1)^j d_D(n-j^2)$ is $(-1)^{n-1} n$ if $n$ is a perfect square and
$0$ otherwise; $\sum_{j=0}^{n} d_F(n-j(j+1)/2)$ is $n$ if $n = k(k+1)/2$ for some natural number
$k$ and $0$ otherwise; $8\sum_{j=1}^{n-1} (-1)^{j+1} d_D(j)\,S(n-j) = n\,S(n) + (-1)^n d_D(n)$;
$4\sum_{j=1}^{n} d_F(j)\,\sigma(2n+1-2j) = n\,\sigma(2n+1)$;
$16\sum_{j=1}^{n-1} d_D(j)\,\tilde\sigma_3(n-j) = d_D(n) - n\,\tilde\sigma_3(n)$; and
$8\sum_{j=1}^{n} d_F(j)\,\bar\sigma_3(n+1-j) = n\,\bar\sigma_3(n+1)$.

These recursions come from the theta functions $\varphi(q) = \sum_{k \in \mathbb{Z}} q^{k^2}$ and
$\psi(q) = \sum_{k \ge 0} q^{k(k+1)/2}$.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, *Glaisher's Divisors and Infinite
Products*, Journal of Integer Sequences 27 (2024), Article 24.1.6, Theorem 14
(`jis-2024-24.1.6-thm-14`). -/
public theorem glaisher_theta_divisor_recursions (n : ℕ) (hn : 0 < n) :
    (dD n) + 2 * ∑ j ∈ Finset.Icc 1 n, (-1) ^ j * dD (n - j ^ 2) =
      (if IsSquare n then (-1) ^ (n - 1) * (n : ℤ) else 0) ∧
    ∑ j ∈ Finset.range (n + 1), dF (n - j * (j + 1) / 2) =
      (if ∃ j : ℕ, j * (j + 1) / 2 = n then (n : ℤ) else 0) ∧
    8 * ∑ j ∈ Finset.Ioo 0 n, (-1) ^ (j + 1) * (dD j) * ((σ₁ (n - j)) - 4 * σdiv 4 (n - j)) =
      (n : ℤ) * ((σ₁ n) - 4 * σdiv 4 n) + (-1) ^ n * dD n ∧
    4 * ∑ j ∈ Finset.Icc 1 n, (dF j) * σ₁ (2 * n + 1 - 2 * j) = (n : ℤ) * σ₁ (2 * n + 1) ∧
    16 * ∑ j ∈ Finset.Ioo 0 n, (dD j) * σtilde₃ (n - j) = (dD n) - (n : ℤ) * σtilde₃ n ∧
    8 * ∑ j ∈ Finset.Icc 1 n, (dF j) * σbar₃ (n + 1 - j) = (n : ℤ) * σbar₃ (n + 1) :=
  ⟨ThetaDivisor.square_shift n hn, ThetaDivisor.triangular_shift n, ThetaDivisor.square_four n hn,
    ThetaDivisor.triangular_four n, ThetaDivisor.square_eight n hn, ThetaDivisor.triangular_eight n⟩

end MetaMathlibExt
