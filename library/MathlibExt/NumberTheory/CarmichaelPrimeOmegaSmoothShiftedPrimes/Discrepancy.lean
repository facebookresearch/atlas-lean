/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Rectangles
import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Short
import Mathlib.Tactic

/-!
# Progression discrepancy for the smoothed von Mangoldt function

We split the Dirichlet convolution before evaluating it. This keeps the small indices
and gives two short factors and one product of factors supported above the cutoff.
-/

open Finset ArithmeticFunction
open Real (log_natCast_nonneg log_le_log log_nonneg)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

private def low (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩

private lemma low_apply (U : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    low U f n = if (n : ℝ) ≤ U then f n else 0 := rfl

private lemma split_vaughan (A B : ArithmeticFunction ℝ) :
    Λ = B + A * ArithmeticFunction.log - A * B * ζ +
      ((μ : ArithmeticFunction ℝ) - A) * ((Λ - B) * ζ) := by
  have h : (μ : ArithmeticFunction ℝ) * ζ = 1 := coe_moebius_mul_coe_zeta
  rw [← vonMangoldt_mul_zeta]
  linear_combination (B - Λ) * h

private lemma conv_bound {f g : ArithmeticFunction ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ j, |g j| ≤ Λ j) (n : ℕ) :
    |(f * g) n| ≤ Real.log n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j ↦ f i * g j),
    ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  simpa using mul_le_mul (hf (n / i)) (hg i) (abs_nonneg _) zero_le_one

private lemma zeta_bound (n : ℕ) : |(ζ : ArithmeticFunction ℝ) n| ≤ 1 := by
  simp [natCoe_apply, zeta_apply]
  split <;> simp

private lemma small_prod {U : ℝ} (hU : 0 ≤ U) (f g : ArithmeticFunction ℝ) (n : ℕ)
    (hn : U ^ 2 < n) : (low U f * low U g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx ↦ ?_
  rw [low_apply, low_apply]
  split_ifs with ha hb
  · have h := mul_le_mul ha hb (by positivity) hU
    rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1, ← sq] at h
    exact (hn.not_ge h).elim
  all_goals simp

private lemma large_prod {U : ℝ} (f g : ArithmeticFunction ℝ) (n : ℕ)
    (hn : (n : ℝ) ≤ U) : ((f - low U f) * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j ↦ (f - low U f) i * g j)]
  refine sum_eq_zero fun i hi ↦ ?_
  have h := (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1)).trans hn
  simp [low_apply, h]

private lemma log_le {X : ℝ} {M m : ℕ} (hM : (M : ℝ) ≤ X) (hm : m ∈ Ioc 0 M) :
    Real.log m ≤ Real.log X := by
  obtain ⟨hm, he⟩ := mem_Ioc.mp hm
  exact log_le_log (by positivity) ((Nat.cast_le.mpr he).trans hM)

private lemma short_weight {P Q X U T : ℝ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hQ : 1 ≤ Q)
    (hQX : Q ≤ X) (hU : 1 ≤ U) (hL : 1 ≤ Real.log X) (hT : 1 ≤ T) (hTX : T ≤ X) :
    |∑ n ∈ Ioc 0 ⌊X⌋₊, low U Λ n * (errorWeight S n * weight T n)| ≤
      Q * U ^ 2 * Real.log X ^ 4 := by
  have hq := zero_lt_one.trans_le hQ
  have hu := zero_le_one.trans hU
  have hl := zero_le_one.trans hL
  have ht := zero_lt_one.trans_le hT
  have hx := ht.le.trans hTX
  have hw (n : ℕ) : |weight T n| ≤ Real.log X := by
    rw [weight, abs_of_nonneg (le_max_right ..)]
    exact max_le ((sub_le_self _ (log_natCast_nonneg n)).trans (log_le_log ht hTX)) hl
  have he (n : ℕ) : |errorWeight S n| ≤ Q * Real.log X := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (Real.log X) ?_).trans ?_)
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS _ hp).1.one_le
      rw [abs_mul, abs_of_nonneg (log_nonneg hp1)]
      refine (mul_le_mul (log_le_log (by positivity) ((hS _ hp).2.2.trans hQX))
        (show |delta p n| ≤ 1 from ?_) (abs_nonneg _) hl).trans_eq (mul_one _)
      have h := one_div_le_one_div_of_le zero_lt_one hp1
      have h' : 0 ≤ 1 / (p : ℝ) := by positivity
      unfold delta
      split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_le hS hQ) hl
  let B := (Ioc 0 ⌊X⌋₊).filter (fun m : ℕ ↦ (m : ℝ) ≤ U)
  have hcard : (B.card : ℝ) ≤ U := by
    have hsub : B ⊆ Ioc 0 ⌊U⌋₊ := fun m hm ↦
      mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1, Nat.le_floor (mem_filter.mp hm).2⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa using Nat.floor_le hu)
  simp only [low_apply, ite_mul, zero_mul, ← sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    (Real.log X * (Q * Real.log X * Real.log X)) ?_).trans ?_)
  · intro n hn
    rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul (vonMangoldt_le_log.trans (log_le (Nat.floor_le hx) (mem_filter.mp hn).1))
      (mul_le_mul (he n) (hw n) (abs_nonneg _) (by positivity)) (by positivity) hl
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    calc
      _ = Q * U * Real.log X ^ 3 := by ring
      _ ≤ _ := by gcongr <;> norm_num; nlinarith

private lemma large_box {X U P Q : ℝ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hP : 0 < P) (hQ : 1 ≤ Q)
    (hQX : Q ≤ X) (hU : 1 ≤ U) (hX : X ≤ Q ^ 2 * U) (M N : ℕ)
    (hn : (N : ℝ) ≤ X) (hmn : (M : ℝ) * N ≤ X) :
    |box M N (μ - low U μ : ArithmeticFunction ℝ) ((Λ - low U Λ) * ζ : ArithmeticFunction ℝ)
      (errorWeight S)| ≤ (4 * Q ^ 2 / P * √X + Q * X / P ^ 2) * Real.log X ^ 2 := by
  have hq := zero_lt_one.trans_le hQ
  have hx := hq.trans_le hQX
  by_cases hm : (M : ℝ) ≤ U
  · have h (m : ℕ) (hm' : m ∈ Ioc 0 M) : (μ - low U μ : ArithmeticFunction ℝ) m = 0 := by
      simp [low_apply, (Nat.cast_le.mpr (mem_Ioc.mp hm').2).trans hm]
    unfold box
    rw [sum_eq_zero (fun m hm' ↦ sum_eq_zero fun _ _ ↦ by rw [h m hm', zero_mul, zero_mul]),
      abs_zero]
    positivity
  by_cases hn' : (N : ℝ) ≤ U
  · have h (n : ℕ) (h' : n ∈ Ioc 0 N) := large_prod Λ (ζ : ArithmeticFunction ℝ) n
        ((Nat.cast_le.mpr (mem_Ioc.mp h').2).trans hn')
    unfold box
    rw [sum_eq_zero (fun _ _ ↦ sum_eq_zero fun n hk ↦ by rw [h n hk, mul_zero, zero_mul]),
      abs_zero]
    positivity
  have hu := zero_lt_one.trans_le hU
  refine box_le hS hP hQ (log_le_log hq hQX) ?_ ?_ hmn ?_ ?_
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left (le_of_not_ge hn')
      (Nat.cast_nonneg M)).trans (hmn.trans hX)) hu
  · apply le_of_mul_le_mul_right _ hu
    rw [mul_comm (N : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_of_not_ge hm) (Nat.cast_nonneg N)).trans (hmn.trans hX)
  · intro m _
    simp only [sub_apply, low_apply]
    split
    · simp
    · rw [sub_zero, intCoe_apply]
      exact_mod_cast abs_moebius_le_one
  · intro n hn''
    rw [mul_comm (Λ - low U Λ)]
    refine (conv_bound zeta_bound ?_ n).trans (log_le hn hn'')
    intro j
    simp only [sub_apply, low_apply]
    split <;> simp [abs_of_nonneg vonMangoldt_nonneg]

/-- For primes `S` in `[P,Q]`, where `0 < P`, `1 ≤ Q ≤ X`, take a cutoff `U ≥ 1`
with `U² < P` and `X ≤ Q² U`. If `log X ≥ 1` and `1 ≤ T ≤ X`, the sum of
`Λ(n) errorWeight(S,n) weight(T,n)` over `1 ≤ n ≤ X` has absolute value at most
`9 Q U² (log X)⁴ + (4 Q² √X / P + Q X / P²) (log X)³`. -/
public lemma discrepancy_le {P Q X U T : ℝ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hP : 0 < P) (hQ : 1 ≤ Q)
    (hQX : Q ≤ X) (hU : 1 ≤ U) (hUP : U ^ 2 < P) (hX : X ≤ Q ^ 2 * U)
    (hL : 1 ≤ Real.log X) (hT : 1 ≤ T) (hTX : T ≤ X) :
    |∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (errorWeight S n * weight T n)| ≤
      9 * Q * U ^ 2 * Real.log X ^ 4 +
        (4 * Q ^ 2 / P * √X + Q * X / P ^ 2) * Real.log X ^ 3 := by
  have hq := zero_lt_one.trans_le hQ
  have hx := hq.trans_le hQX
  have hu := zero_le_one.trans hU
  have hl := zero_le_one.trans hL
  let F (c : ArithmeticFunction ℝ) := ∑ n ∈ Ioc 0 ⌊X⌋₊, c n * (errorWeight S n * weight T n)
  let A := low U μ
  let B := low U Λ
  have hA (m : ℕ) : |A m| ≤ 1 := by
    unfold A
    rw [low_apply]
    split
    · rw [intCoe_apply]
      exact_mod_cast abs_moebius_le_one
    · simp
  have hB (m : ℕ) : |B m| ≤ Λ m := by
    unfold B; rw [low_apply]; split <;> simp [abs_of_nonneg vonMangoldt_nonneg]
  have h1 : |F (A * ArithmeticFunction.log)| ≤ 4 * Q * U ^ 2 * Real.log X ^ 3 * Real.log X := by
    refine convolution_le hT hTX _ _ _ (by positivity) ?_
    intro M N _ hn _
    refine short_le hS hQ (log_le_log hq hQX) (sq_nonneg _) hUP ?_
      (fun m _ ↦ (hA m).trans hL) ?_ ?_ ?_
    · intro m hm
      simp [A, low_apply, not_le.mpr (show U < (m : ℝ) by nlinarith)]
    · intro m n hmn
      simp only [log_apply]
      rcases m.eq_zero_or_pos with rfl | hm
      · simpa using log_natCast_nonneg n
      exact log_le_log (by positivity) (Nat.cast_le.mpr hmn)
    · simp
    · rcases N.eq_zero_or_pos with rfl | h
      · simpa using hl
      exact log_le_log (by positivity) hn
  have h2 : |F (A * B * ζ)| ≤ 4 * Q * U ^ 2 * Real.log X ^ 3 * Real.log X := by
    refine convolution_le hT hTX _ _ _ (by positivity) ?_
    intro M N hm _ _
    refine short_le hS hQ (log_le_log hq hQX) (sq_nonneg _) hUP (small_prod hu _ _)
      (fun m h ↦ (conv_bound hA hB m).trans (log_le hm h)) ?_ ?_ ?_
    · intro m n hmn
      by_cases h : m = 0
      · rw [h, ArithmeticFunction.map_zero, natCoe_apply]; positivity
      have h' : n ≠ 0 := by omega
      simp only [natCoe_apply, zeta_apply_ne h, zeta_apply_ne h', le_refl]
    · simp
    · exact (le_abs_self _).trans ((zeta_bound N).trans hL)
  have h3 : |F ((μ - A) * ((Λ - B) * ζ))| ≤
      (4 * Q ^ 2 / P * √X + Q * X / P ^ 2) * Real.log X ^ 2 * Real.log X := by
    exact convolution_le hT hTX _ _ _ (by positivity)
      (fun M N _ hn hmn ↦ large_box hS hP hQ hQX hU hX M N hn hmn)
  have he : F Λ = F B + F (A * ArithmeticFunction.log) - F (A * B * ζ) +
      F ((μ - A) * ((Λ - B) * ζ)) := by
    conv_lhs => rw [split_vaughan A B]
    simp only [F, add_apply, sub_apply, add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib]
  change |F Λ| ≤ _
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (short_weight hS hQ hQX hU hL hT hTX) h1))
      h2)) h3).trans_eq ?_)
  ring

end

end MetaMathlibExt.SmoothShiftedPrimes
