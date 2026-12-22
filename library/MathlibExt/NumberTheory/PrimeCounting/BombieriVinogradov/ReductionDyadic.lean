/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Bombieri–Vinogradov: dyadic summation over moduli

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapter 28)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open Finset

/-- **Dyadic summation over moduli.** Let $Q \ge 1$, $D \ge 1$, let $h \ge 0$ and
$a, b, c \ge 0$, and suppose that
$\sum_{d \le R} \frac{d}{\varphi(d)} h(d) \le a + bR + cR^2$ for every $1 \le R \le Q$. Then
$$\sum_{D < d \le Q} \frac{h(d)}{\varphi(d)} \le \frac{4a}{D}
+ 2b \bigl(\lfloor \log_2 Q \rfloor + 1\bigr) + 8cQ.$$

Source: [H. Davenport, *Multiplicative Number Theory*
(Chapter 28)][davenport1980multiplicative]; the explicit constants are derived here. -/
theorem sum_inv_totient_mul_le_dyadic {Q : ℕ} (hQ : 1 ≤ Q) {D : ℝ} (hD : 1 ≤ D) (h : ℕ → ℝ)
    (hh : ∀ d, 0 ≤ h d) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : ∀ R : ℕ, 1 ≤ R → R ≤ Q →
      ∑ d ∈ Icc 1 R, ((d : ℝ) / d.totient) * h d ≤ a + b * R + c * (R : ℝ) ^ 2) :
    ∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => D < d), (1 : ℝ) / d.totient * h d ≤
      4 * a / D + 2 * b * (Nat.log 2 Q + 1) + 8 * c * Q := by
  classical
  set N := Nat.log 2 Q + 1 with hN
  set j₀ := Nat.log 2 ⌊D⌋₊ with hj₀
  set S := (Icc 1 Q).filter (fun d : ℕ => D < d) with hS
  have hDpos : 0 < D := by linarith
  have hmaps : ∀ d ∈ S, Nat.log 2 d ∈ Ico j₀ N := by
    intro d hd
    simp only [hS, mem_filter, mem_Icc] at hd
    simp only [mem_Ico]
    constructor
    · apply Nat.log_mono_right
      have : (⌊D⌋₊ : ℝ) ≤ d := (Nat.floor_le hDpos.le).trans hd.2.le
      exact_mod_cast this
    · exact Nat.lt_succ_of_le (Nat.log_mono_right hd.1.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- bound each dyadic block
  have hblock : ∀ j ∈ Ico j₀ N,
      ∑ d ∈ S.filter (fun d => Nat.log 2 d = j), (1 : ℝ) / d.totient * h d ≤
        a * (1 / 2) ^ j + 2 * b + 4 * c * 2 ^ j := by
    intro j hj
    set R := min (2 ^ (j + 1)) Q with hR
    have hR1 : 1 ≤ R := le_min (Nat.one_le_two_pow) hQ
    have hRQ : R ≤ Q := min_le_right _ _
    have hR2 : (R : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast min_le_left _ _
    have hpow : (0 : ℝ) < 2 ^ j := by positivity
    calc ∑ d ∈ S.filter (fun d => Nat.log 2 d = j), (1 : ℝ) / d.totient * h d
        ≤ ∑ d ∈ S.filter (fun d => Nat.log 2 d = j),
            (1 / 2 ^ j) * (((d : ℝ) / d.totient) * h d) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [hS, mem_filter, mem_Icc] at hd
          have hd1 : 1 ≤ d := hd.1.1.1
          have hdj : (2 : ℝ) ^ j ≤ d := by
            rw [← hd.2]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have ht : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
          have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
          rw [show (1 : ℝ) / d.totient * h d = (1 / d) * ((d / d.totient) * h d) by
            field_simp]
          gcongr
          · exact mul_nonneg (by positivity) (hh d)
      _ = (1 / 2 ^ j) * ∑ d ∈ S.filter (fun d => Nat.log 2 d = j), ((d : ℝ) / d.totient) * h d := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2 ^ j) * ∑ d ∈ Icc 1 R, ((d : ℝ) / d.totient) * h d := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
            fun d _ _ => mul_nonneg (by positivity) (hh d)
          simp only [hS, mem_filter, mem_Icc] at hd
          simp only [mem_Icc, hR]
          refine ⟨hd.1.1.1, le_min ?_ hd.1.1.2⟩
          have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) d
          rw [hd.2] at this
          exact this.le
      _ ≤ (1 / 2 ^ j) * (a + b * R + c * (R : ℝ) ^ 2) := by gcongr; exact hK R hR1 hRQ
      _ ≤ a * (1 / 2) ^ j + 2 * b + 4 * c * 2 ^ j := by
          have h1 : (1 / 2 ^ j) * (b * R) ≤ 2 * b := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpow]
            calc b * R ≤ b * 2 ^ (j + 1) := by gcongr
              _ = 2 * b * 2 ^ j := by ring
          have h2 : (1 / 2 ^ j) * (c * (R : ℝ) ^ 2) ≤ 4 * c * 2 ^ j := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpow]
            have hR0 : (0 : ℝ) ≤ R := by positivity
            calc c * (R : ℝ) ^ 2 ≤ c * (2 ^ (j + 1)) ^ 2 := by gcongr
              _ = 4 * c * 2 ^ j * 2 ^ j := by ring
          have h3 : (1 / 2 ^ j) * a = a * (1 / 2) ^ j := by rw [one_div_pow]; ring
          nlinarith [h1, h2, h3]
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hgeomA : ∑ j ∈ Ico j₀ N, a * (1 / 2 : ℝ) ^ j ≤ 4 * a / D := by
    rw [← Finset.mul_sum]
    have hg : ∑ j ∈ Ico j₀ N, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2) ^ j₀ := by
      rcases le_or_gt N j₀ with hle | hlt
      · rw [Finset.Ico_eq_empty_of_le hle]; simp
      · rw [Finset.sum_Ico_eq_sum_range]
        simp_rw [pow_add, ← Finset.mul_sum]
        rw [mul_comm]
        gcongr
        exact sum_geometric_two_le _
    have hD2 : D < 2 ^ (j₀ + 1) := by
      have h1 : D < ⌊D⌋₊ + 1 := Nat.lt_floor_add_one D
      have h2 : ⌊D⌋₊ < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : ((⌊D⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (j₀ + 1) := by exact_mod_cast h2
      linarith
    have hhalf : 2 * (1 / 2 : ℝ) ^ j₀ ≤ 4 / D := by
      rw [one_div_pow, le_div_iff₀ hDpos]
      have : (2 : ℝ) ^ (j₀ + 1) = 2 * 2 ^ j₀ := by ring
      rw [this] at hD2
      have hp : (0 : ℝ) < 2 ^ j₀ := by positivity
      field_simp
      nlinarith
    calc a * ∑ j ∈ Ico j₀ N, (1 / 2 : ℝ) ^ j ≤ a * (4 / D) := by gcongr; exact hg.trans hhalf
      _ = 4 * a / D := by ring
  have hB : ∑ j ∈ Ico j₀ N, 2 * b ≤ 2 * b * (Nat.log 2 Q + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_comm]
    gcongr
    have : N - j₀ ≤ N := Nat.sub_le _ _
    exact_mod_cast this
  have hC : ∑ j ∈ Ico j₀ N, 4 * c * (2 : ℝ) ^ j ≤ 8 * c * Q := by
    rw [← Finset.mul_sum]
    have h1 : ∑ j ∈ Ico j₀ N, (2 : ℝ) ^ j ≤ ∑ j ∈ range N, (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
        simp only [mem_Ico] at hj; simp [hj.2]) fun _ _ _ => by positivity
    have h2 : ∑ j ∈ range N, (2 : ℝ) ^ j ≤ 2 ^ N := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    have h3 : (2 : ℝ) ^ N ≤ 2 * Q := by
      rw [hN, pow_succ, mul_comm]
      gcongr
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc 4 * c * ∑ j ∈ Ico j₀ N, (2 : ℝ) ^ j ≤ 4 * c * (2 * Q) := by
          gcongr; exact h1.trans (h2.trans h3)
      _ = 8 * c * Q := by ring
  linarith

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
