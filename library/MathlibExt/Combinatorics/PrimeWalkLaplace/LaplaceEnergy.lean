/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceKernel
public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceMass
import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceTriangular
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import Mathlib.Tactic

/-!
# Divisor and logarithm estimates for bilinear sums

We need the first absolute moment below the exponential cutoff and the second moment
on arbitrary finite sets. The divisor estimate uses submultiplicativity to reduce the
moment order, and the logarithmic estimate spends part of the excess exponent over one.
-/

open Finset Real Filter

namespace MathlibExt.Combinatorics.PrimeWalk

/-- At each index the absolute value of a real sequence is bounded by the divisor count
or by the logarithm. In particular the sequence vanishes at zero. -/
@[expose] public def Controlled (a : ℕ → ℝ) : Prop :=
  ∀ n, |a n| ≤ (n.divisors.card : ℝ) ∨ |a n| ≤ log n

variable {s X : ℝ} {a : ℕ → ℝ}

/-- For large scales and all exponents at least `1 + step X`, the reciprocal powers
on every finite subset of the naturals sum to at most `2 X^16`. -/
public lemma rho_sum_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {s : ℝ}, 1 + step X ≤ s →
      ∀ S : Finset ℕ, ∑ n ∈ S, rho s n ≤ 2 * X ^ 16 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (by decide : 16 ≠ 0)).eventually eventual_zeta_bound] with X hx hz
  intro s hs S
  have hp := step_pos hx
  have h : Summable (rho (1 + step X)) := Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine le_trans ?_ ((h.sum_le_tsum S fun n _ => rho_nonneg _ _).trans hz)
  refine sum_le_sum fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rho, Real.zero_rpow (show s ≠ 0 by linarith),
      Real.zero_rpow (show 1 + step X ≠ 0 by linarith)]
  exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs)

private lemma divisor_moment {B : ℝ} (hb : ∀ S : Finset ℕ, ∑ n ∈ S, rho s n ≤ B)
    (r : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, rho s n * (n.divisors.card : ℝ) ^ r ≤ B ^ (2 ^ r : ℕ) := by
  induction r generalizing S with
  | zero => simpa using hb S
  | succ r ih =>
    let w (n : ℕ) := rho s n * (n.divisors.card : ℝ) ^ r
    have hw (n) : 0 ≤ w n := mul_nonneg (rho_nonneg ..) (by positivity)
    let D := S.biUnion Nat.divisors
    rw [pow_succ (2 : ℕ), pow_mul]
    calc
      _ = ∑ n ∈ S, ∑ _d ∈ n.divisors, w n := by
        simp [w, pow_succ, mul_comm, mul_assoc]
      _ ≤ (∑ d ∈ D, w d) ^ 2 := by
        rw [sq, sum_mul_sum, ← sum_product', sum_sigma']
        apply Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2))
        · rintro ⟨n,d⟩ h ⟨m,e⟩ h' he
          obtain ⟨rfl, heq⟩ : d = e ∧ n / d = m / e := by simpa using he
          have hn : d ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
          have hm : d ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp h').2).1
          have : n = m := by rw [← Nat.div_mul_cancel hn, heq, Nat.div_mul_cancel hm]
          subst m
          rfl
        · intro p hp
          obtain ⟨⟨n,d⟩, h, rfl⟩ := mem_image.mp hp
          obtain ⟨hn, hd⟩ := mem_sigma.mp h
          exact mem_product.mpr ⟨mem_biUnion.mpr ⟨n, hn, hd⟩, mem_biUnion.mpr
            ⟨n, hn, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,
              (Nat.mem_divisors.mp hd).2⟩⟩⟩
        · rintro ⟨n,d⟩ h
          have he : d * (n / d) = n :=
            Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
          have hc := MetaMathlibExt.DirichletPolynomial.card_divisors_mul_le d (n / d)
          rw [he] at hc
          have he' : rho s n = rho s d * rho s (n / d) := by
            simp only [rho, ← mul_div_mul_comm, one_mul, ← Real.mul_rpow (Nat.cast_nonneg d)
              (Nat.cast_nonneg (n / d)), ← Nat.cast_mul, he]
          change w n ≤ w d * w (n / d)
          unfold w
          rw [mul_mul_mul_comm (rho s d), ← mul_pow, ← he']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast hc) _) (rho_nonneg ..)
        · exact fun _ _ _ => mul_nonneg (hw _) (hw _)
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun n _ => hw n) (ih D) _

private lemma log_square_bound {Y : ℝ} (hy : 0 < Y) (hs : 1 + 3 * Y⁻¹ ≤ s)
    (hz : ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + Y⁻¹) ≤ 2 * Y) (S : Finset ℕ) :
    ∑ n ∈ S, rho s n * log n ^ 2 ≤ Y ^ 2 * (2 * Y) := by
  have h : Summable (rho (1 + Y⁻¹)) :=
    Real.summable_one_div_nat_rpow.mpr (lt_add_of_pos_right _ (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((h.sum_le_tsum S fun n _ => rho_nonneg _ _).trans hz) (sq_nonneg Y))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (rho_nonneg ..)
  have hp : 0 < (n : ℝ) := by positivity
  have hl : log n ≤ Y * (n : ℝ) ^ Y⁻¹ := by
    rw [← div_le_iff₀' hy, div_eq_inv_mul, ← Real.log_rpow hp]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ rho s n * (Y * (n : ℝ) ^ Y⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg n) hl 2) (rho_nonneg ..)
    _ = Y ^ 2 * (1 / (n : ℝ) ^ (s - Y⁻¹ * 2)) := by
      rw [rho, rpow_sub hp, Real.rpow_mul hp.le, Real.rpow_two]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
        (by linarith))) (sq_nonneg _)

/-- For large `X`, the second moment of any controlled sequence on a finite set, with
weights `rho s` at any `s ≥ 1 + step X`, is at most `X^80`. -/
public theorem energy_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {s : ℝ}, 1 + step X ≤ s → ∀ {a}, Controlled a →
      ∀ S : Finset ℕ, ∑ n ∈ S, rho s n * a n ^ 2 ≤ X ^ 80 := by
  filter_upwards [eventually_ge_atTop (20 : ℝ), rho_sum_bound,
    (tendsto_pow_atTop (by decide : 17 ≠ 0)).eventually eventual_zeta_bound] with X hx hr hz
  intro s hs a ha S
  have hp : 0 < X := by linarith
  have h' : 1 + 3 * (X ^ 17)⁻¹ ≤ s := by
    refine le_trans (add_le_add le_rfl ?_) hs
    rw [step, ← div_eq_mul_inv, ← one_div (X ^ 16), div_le_div_iff₀ (by positivity)
      (by positivity), one_mul, pow_succ X 16, mul_comm]
    gcongr
    linarith
  have hl := log_square_bound (by positivity) h' hz S
  refine le_trans ?_ (le_trans (add_le_add (divisor_moment (hr hs) 2 S) hl) ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [← mul_add, ← sq_abs (a n)]
    apply mul_le_mul_of_nonneg_left _ (rho_nonneg ..)
    rcases ha n with ht | ht
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (abs_nonneg _) ht _) (sq_nonneg _)
    exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) ht _)
  calc
    _ = 16 * X ^ 64 + 2 * X ^ 51 := by ring
    _ ≤ 16 * X ^ 64 + 2 * X ^ 64 := by
      have : 1 ≤ X := by linarith
      gcongr; norm_num
    _ = X ^ 64 * 18 := by ring
    _ ≤ X ^ 64 * X := by gcongr; linarith
    _ ≤ X ^ 80 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide)


/-- For `X ≥ 100` and `s ≥ 1`, the weighted sum of absolute values of a controlled
sequence below the cutoff is at most `X^4`. We use
`MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le` with order one. -/
public theorem short_bound (hx : 100 ≤ X) (hs : 1 ≤ s) (ha : Controlled a)
    {b : ℕ} (hb : b ≤ cutoff X) :
    ∑ n ∈ range b, rho s n * |a n| ≤ X ^ 4 := by
  have hp : 0 < X := by linarith
  have hl := log_cutoff_le (show 1 ≤ X by linarith)
  have hd : ∑ n ∈ range (cutoff X), (n.divisors.card : ℝ) / n ≤
      (1 + log (cutoff X)) ^ 2 := by
    have hd := MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 1 (cutoff X)
    simp only [pow_one] at hd
    refine le_trans ?_ hd
    apply le_trans (b := ∑ n ∈ range (cutoff X + 1), (n.divisors.card : ℝ) / n)
    · rw [sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)
    rw [← sum_range_add_sum_Ico _ (show 1 ≤ cutoff X + 1 by omega), Ico_add_one_right_eq_Icc]
    simp
  calc
    _ ≤ ∑ n ∈ range (cutoff X), rho s n * |a n| :=
      sum_le_sum_of_subset_of_nonneg (range_mono hb) fun n _ _ =>
        mul_nonneg (rho_nonneg ..) (abs_nonneg _)
    _ ≤ ∑ n ∈ range (cutoff X), ((n.divisors.card : ℝ) / n + 5 * X * (n : ℝ)⁻¹) := by
      apply sum_le_sum
      intro n hn
      rw [div_eq_mul_inv, ← add_mul, mul_comm _ ((n : ℝ)⁻¹)]
      refine mul_le_mul (rho_le_inv hs _) ?_ (abs_nonneg _) (by positivity)
      rcases ha n with h | h
      · exact le_add_of_le_of_nonneg h (by positivity)
      refine le_add_of_nonneg_of_le (by positivity) (h.trans ?_)
      rcases eq_or_ne n 0 with rfl | hn'
      · simp only [Nat.cast_zero, log_zero]; positivity
      exact (Real.log_le_log (by positivity)
        (show (n : ℝ) ≤ cutoff X by exact_mod_cast (mem_range.mp hn).le)).trans hl
    _ ≤ (1 + log (cutoff X)) ^ 2 + 5 * X * (1 + log (cutoff X)) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add hd (mul_le_mul_of_nonneg_left (sum_inv_range_le _) (by positivity))
    _ ≤ (6 * X) ^ 2 + 5 * X * (6 * X) := by
      have := log_natCast_nonneg (cutoff X)
      gcongr <;> linarith
    _ = 66 * X ^ 2 := by ring
    _ ≤ X ^ 2 * X ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

end MathlibExt.Combinatorics.PrimeWalk
