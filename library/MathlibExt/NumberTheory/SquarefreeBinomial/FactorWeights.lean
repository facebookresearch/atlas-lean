/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import MathlibExt.NumberTheory.VaughanIdentity
import Mathlib.Tactic.GCongr

/-!
# Coefficients in Vaughan's identity

Group the two short factors by Dirichlet convolution. Both this coefficient
and the sum of the long von Mangoldt factors are bounded by the logarithm
of the argument, by the divisor sum of the von Mangoldt function.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- Write `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt` as a sum on a filtered range. -/
private lemma lambda_conv (m : ℕ) :
    Λ m = ∑ d ∈ (range (m + 1)).filter (· ∣ m),
      (μ : ArithmeticFunction ℝ) d * Real.log (m / d : ℕ) := by
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.filter_dvd_eq_divisors hm, ← moebius_mul_log_eq_vonMangoldt,
    ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun i j => (μ : ArithmeticFunction ℝ) i * ArithmeticFunction.log j)]
  rfl

/-- Write `ArithmeticFunction.coe_moebius_mul_coe_zeta` as a sum on a filtered range. -/
private lemma mu_conv (m : ℕ) :
    ∑ d ∈ (range (m + 1)).filter (· ∣ m), (μ : ArithmeticFunction ℝ) d =
      if m = 1 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  rw [Nat.filter_dvd_eq_divisors hm, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private noncomputable def cut (p : ℕ → Prop) [DecidablePred p]
    (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun i => if p i then f i else 0, by simp⟩

private lemma cut_apply (p : ℕ → Prop) [DecidablePred p] (f : ArithmeticFunction ℝ) (i : ℕ) :
    cut p f i = if p i then f i else 0 := rfl

private lemma pair_conv (p : ℕ → Prop) [DecidablePred p] {n : ℕ} (hn : n ≠ 0) :
    ∑ b ∈ (range (n + 1)).filter (fun b => b ∣ n ∧ p b),
      ∑ c ∈ (range (n + 1)).filter (fun c => p c ∧ b * c ∣ n),
        (μ : ArithmeticFunction ℝ) b * Λ c =
      (cut p μ * (cut p Λ * ζ)) n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun b m => cut p μ b * (cut p Λ * ζ) m), ← filter_filter, Nat.filter_dvd_eq_divisors hn]
  simp only [cut_apply, ite_mul, zero_mul, ← sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have hbn := Nat.dvd_of_mem_divisors (mem_filter.mp hb).1
  have hp := Nat.pos_of_dvd_of_pos hbn (Nat.pos_of_ne_zero hn)
  have hq : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hbn) hp
  have he : (range (n + 1)).filter (fun c => p c ∧ b * c ∣ n) =
      (n / b).divisors.filter p := by
    ext c
    simp only [mem_filter, mem_range, Nat.mem_divisors, hq.ne', ne_eq, not_false_eq_true,
      and_true, Nat.dvd_div_iff_mul_dvd hbn]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun ⟨h₁, h₂⟩ =>
      ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        ((dvd_mul_left _ _).trans h₁)), h₂, h₁⟩⟩
  rw [he, coe_mul_zeta_apply, sum_filter]
  simp only [cut_apply, mul_sum, mul_ite, mul_zero]

/-- Apply `ArithmeticFunction.abs_moebius_le_one` on the retained terms. -/
private lemma cut_mu_le (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    |cut p μ m| ≤ 1 := by
  rw [cut_apply]
  split
  · rw [intCoe_apply]
    exact_mod_cast abs_moebius_le_one (n := m)
  · simp

private lemma cut_lambda_le (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    |cut p Λ m| ≤ Λ m := by
  rw [cut_apply]
  split
  · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
  · simp

private lemma short_le (U m : ℕ) :
    |(cut (· ≤ U) μ * cut (· ≤ U) Λ) m| ≤ Real.log m := by
  rw [mul_comm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun c b => cut (· ≤ U) Λ c * cut (· ≤ U) μ b), ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  rw [abs_mul]
  simpa using mul_le_mul (cut_lambda_le (· ≤ U) c) (cut_mu_le (· ≤ U) (m / c))
    (abs_nonneg _) vonMangoldt_nonneg

private lemma short_zero {U m : ℕ} (h : U ^ 2 < m) :
    (cut (· ≤ U) μ * cut (· ≤ U) Λ) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun ⟨b, c⟩ hbc => ?_
  have he : b * c = m := (Nat.mem_divisorsAntidiagonal.mp hbc).1
  simp only [cut_apply]
  by_cases hb : b ≤ U
  · have hc : ¬c ≤ U := fun hc => h.not_ge (by
      rw [← he, sq]; exact Nat.mul_le_mul hb hc)
    simp [hc]
  · simp [hb]

/-- For every natural cutoff `U`, Vaughan's identity with both cutoffs
equal to `U` gives a decomposition for all `n > U`. The short coefficients
`A,B` vanish above `U,U²` respectively and both long coefficients `C,D`
vanish at and below `U`. The first and third are bounded in absolute value
by one and the other two by the logarithm of their argument. This uses
`MetaMathlibExt.vaughan_identity_general` and `ArithmeticFunction.vonMangoldt_sum`. -/
theorem vaughan_weights (U : ℕ) :
    ∃ A B C D : ℕ → ℝ,
      (∀ m, |A m| ≤ 1 ∧ |B m| ≤ Real.log m ∧ |C m| ≤ 1 ∧ |D m| ≤ Real.log m) ∧
      (∀ m, U < m → A m = 0) ∧ (∀ m, U ^ 2 < m → B m = 0) ∧
      (∀ m ≤ U, C m = 0 ∧ D m = 0) ∧
      ∀ n > U, Λ n = ∑ m ∈ n.divisors,
        (A m * Real.log (n / m : ℕ) - B m + C m * D (n / m)) := by
  refine ⟨cut (· ≤ U) μ, (cut (· ≤ U) μ * cut (· ≤ U) Λ : ArithmeticFunction ℝ), cut (U < ·) μ,
    (cut (U < ·) Λ * ζ : ArithmeticFunction ℝ), ?_, ?_, fun _ h => short_zero h, ?_, ?_⟩
  · intro m
    refine ⟨cut_mu_le _ _, short_le _ _, cut_mu_le _ _, ?_⟩
    rw [coe_mul_zeta_apply, ← vonMangoldt_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => cut_lambda_le _ i)
  · intro m h
    simp [cut_apply, h.not_ge]
  · intro m h
    rw [coe_mul_zeta_apply]
    refine ⟨by simp [cut_apply, h.not_gt], sum_eq_zero fun i hi => ?_⟩
    simp [cut_apply, ((Nat.divisor_le hi).trans h).not_gt]
  intro n hn
  have hn' : n ≠ 0 := by omega
  rw [MetaMathlibExt.vaughan_identity_general (μ : ArithmeticFunction ℝ) Λ (fun i => Real.log i)
    U U n hn
    lambda_conv mu_conv, pair_conv (· ≤ U) hn', pair_conv (U < ·) hn', ← mul_assoc,
    coe_mul_zeta_apply, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun b m => cut (U < ·) μ b * (cut (U < ·) Λ * ζ) m), ← filter_filter,
    Nat.filter_dvd_eq_divisors hn', sum_add_distrib, sum_sub_distrib, sum_filter]
  simp only [cut_apply, ite_mul, zero_mul]

end MathlibExt.NumberTheory.SquarefreeBinomial
