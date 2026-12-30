/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.RemoveSmoothing
public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Partial summation in a residue class

Abel summation and integration by parts express the counting error as a
boundary term and an integral of the error for logarithmic weights. Keep the
lower endpoint at two. Only the interval from the square root of the cutoff
onwards requires a uniform estimate for the weighted sum.
-/

open Finset MeasureTheory Real
noncomputable section

namespace Chebyshev

variable {q : ℕ} {x : ℝ}

private def diff (r : ZMod q) (x : ℝ) :=
  (∑ n ∈ Icc 0 ⌊x⌋₊, primeClassWeight r n) - x / q.totient

private def kernel (t : ℝ) := deriv (fun u ↦ (log u)⁻¹) t

private lemma continuous_kernel (x : ℝ) : ContinuousOn kernel (Set.Icc 2 x) := by
  unfold kernel
  simp only [deriv_inv_log_apply]
  intro t ht
  have ht' : 1 < t := by linarith [ht.1]
  have h₀ : t ≠ 0 := by linarith
  have h₁ : log t ^ 2 ≠ 0 := pow_ne_zero _ (log_pos ht').ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop

private lemma integrable_diff (r : ZMod q) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ kernel t * diff r t) volume 2 x := by
  simp only [diff, mul_sub]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  exact (integrableOn_mul_sum_Icc _ (by norm_num) (continuous_kernel x).integrableOn_Icc).sub
    ((continuous_kernel x).mul (continuousOn_id.div_const _)).integrableOn_Icc

/-- Apply `sum_mul_eq_sub_integral_mul₁` to the prime weights in the class of $b$ modulo $q$
and the reciprocal logarithm for $x ≥ 2$. -/
private lemma count_eq (b : ℕ) (hx : 2 ≤ x) :
    (Nat.primeCountingMod ⌊x⌋₊ q b : ℝ) =
      (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, primeClassWeight (b : ZMod q) n) -
      ∫ t in (2 : ℝ)..x, kernel t *
        ∑ n ∈ Icc 0 ⌊t⌋₊, primeClassWeight (b : ZMod q) n := by
  rw [Nat.primeCountingMod_eq_card_filter_range, Nat.range_succ_eq_Icc_zero, card_eq_sum_ones,
    sum_filter]
  push_cast
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * primeClassWeight (b : ZMod q) n
  · refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : n.Prime
    · have he := log_ne_zero_of_pos_of_ne_one (by exact_mod_cast h.pos : 0 < (n : ℝ))
        (by exact_mod_cast h.ne_one)
      simp [primeClassWeight, h, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
        ZMod.natCast_eq_natCast_iff, ArithmeticFunction.vonMangoldt_apply_prime, he]
    · simp [primeClassWeight, h]
  rw [intervalIntegral.integral_of_le hx]
  refine sum_mul_eq_sub_integral_mul₁ (primeClassWeight (b : ZMod q))
    (f := fun u ↦ (log u)⁻¹) (by simp [primeClassWeight]) (by simp [primeClassWeight]) x ?_
    (continuous_kernel x).integrableOn_Icc
  intro t ht
  exact differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])

private lemma parts (m : ℝ) (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, (log t)⁻¹) / m =
      (log x)⁻¹ * (x / m) - (log 2)⁻¹ * (2 / m) -
        ∫ t in (2 : ℝ)..x, kernel t * (t / m) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ (log t)⁻¹) (v := fun t ↦ t / m)
    (u' := kernel) (v' := fun _ ↦ 1 / m) (a := 2) (b := x)
    (by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact (differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
        (by linarith [ht.1])).hasDerivAt)
    (fun t _ ↦ (hasDerivAt_id' t).div_const m)
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]; exact
      (continuous_kernel x).integrableOn_Icc) intervalIntegrable_const
  simpa only [← div_eq_mul_one_div, intervalIntegral.integral_div] using h

private lemma error_eq (b : ℕ) (hx : 2 ≤ x) :
    (Nat.primeCountingMod ⌊x⌋₊ q b : ℝ) - (∫ t in (2 : ℝ)..x, (log t)⁻¹) / q.totient =
      (log x)⁻¹ * diff (b : ZMod q) x + (log 2)⁻¹ * (2 / q.totient) -
        ∫ t in (2 : ℝ)..x, kernel t * diff (b : ZMod q) t := by
  have h₁ : IntegrableOn (fun t ↦ kernel t *
      ∑ n ∈ Icc 0 ⌊t⌋₊, primeClassWeight (b : ZMod q) n) (Set.Icc 2 x) :=
    integrableOn_mul_sum_Icc _ (by norm_num) (continuous_kernel x).integrableOn_Icc
  have h₂ : IntegrableOn (fun t ↦ kernel t * (t / q.totient)) (Set.Icc 2 x) :=
    ((continuous_kernel x).mul (continuousOn_id.div_const _)).integrableOn_Icc
  rw [count_eq b hx, parts _ hx]
  simp only [diff, mul_sub]
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr h₁)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr h₂)]
  ring

private lemma crude [NeZero q] (r : ZMod q) {t : ℝ} (ht : 2 ≤ t) :
    |diff r t| ≤ (log 4 + 5) * t := by
  have hp : 0 ≤ t := by linarith
  have hm : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : (∑ n ∈ Icc 0 ⌊t⌋₊, primeClassWeight r n) ≤ psi t := by
    rw [psi_eq_sum_Icc]
    refine sum_le_sum fun n _ ↦ ?_
    unfold primeClassWeight
    split
    · exact ArithmeticFunction.vonMangoldt.residueClass_le r n
    · exact ArithmeticFunction.vonMangoldt_nonneg
  unfold diff
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sum_nonneg (fun n _ ↦ primeClassWeight_nonneg r n)),
    abs_of_nonneg (by positivity : 0 ≤ t / q.totient)]
  linarith [psi_le_const_mul_self hp, div_le_self hp hm]

private lemma integral_bound {u v D : ℝ} (hu : 2 ≤ u) (hv : u ≤ v) (hd : 0 ≤ D)
    (r : ZMod q) (h : ∀ t ∈ Set.Icc u v, |diff r t| ≤ D * t) :
    |∫ t in u..v, kernel t * diff r t| ≤ D / log 2 ^ 2 * v := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D / log 2 ^ 2) ?_).trans ?_
  · intro t ht
    have ht' := Set.uIoc_subset_uIcc ht
    rw [Set.uIcc_of_le hv] at ht'
    have ht₂ : 2 ≤ t := hu.trans ht'.1
    have hp : 0 < t := by linarith
    have hl := log_le_log (by norm_num : (0 : ℝ) < 2) ht₂
    have hlt := h₂.trans_le hl
    rw [Real.norm_eq_abs, abs_mul, kernel, deriv_inv_log_apply, abs_div, abs_neg,
      abs_of_pos (inv_pos.mpr hp), abs_of_pos (by positivity : 0 < log t ^ 2)]
    refine (mul_le_mul_of_nonneg_left (h t ht') (by positivity : 0 ≤ t⁻¹ / log t ^ 2)).trans ?_
    rw [show t⁻¹ / log t ^ 2 * (D * t) = D / log t ^ 2 by field_simp]
    gcongr
  · rw [abs_of_nonneg (sub_nonneg.mpr hv)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Let $q>0$, $b$ be any natural number, $x ≥ 4$, $\log x ≥ 1$, and $D ≥ 0$. For $\sqrt x ≤ t
≤ x$, assume the sum of $\log p$ over primes $p ≤ t$ in the class of $b$ modulo $q$ differs
from $t/φ(q)$ by at most $Dt$. Then the prime count in this class through $x$ differs from
$(\int_2^x dt/\log t)/φ(q)$ by at most $Dx+2/\log 2+((\log 4+5)\sqrt x+Dx)/(\log 2)^2$. -/
public theorem primeCountingMod_error_of_weights [NeZero q] (b : ℕ) (hx : 4 ≤ x)
    (hl : 1 ≤ log x) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ t ∈ Set.Icc (√x) x,
      |(∑ n ∈ Icc 0 ⌊t⌋₊, primeClassWeight (b : ZMod q) n) - t / q.totient| ≤ D * t) :
    |(Nat.primeCountingMod ⌊x⌋₊ q b : ℝ) - (∫ t in (2 : ℝ)..x, (log t)⁻¹) / q.totient| ≤
      D * x + 2 / log 2 + ((log 4 + 5) / log 2 ^ 2 * √x + D / log 2 ^ 2 * x) := by
  have hs : 2 ≤ √x := le_sqrt_of_sq_le (by linarith)
  have hu : √x ≤ x := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hx₂ := hs.trans hu
  have hm : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hi := integrable_diff (b : ZMod q) hx₂
  rw [error_eq b hx₂, ← intervalIntegral.integral_add_adjacent_intervals (b := √x)
    (hi.mono_set (by rw [Set.uIcc_of_le hs, Set.uIcc_of_le hx₂]; exact Set.Icc_subset_Icc_right hu))
    (hi.mono_set (by rw [Set.uIcc_of_le hu, Set.uIcc_of_le hx₂]; exact Set.Icc_subset_Icc_left hs))]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < log x))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hl)).trans
      (h x ⟨hu, le_rfl⟩)
  · rw [abs_of_nonneg (by positivity : 0 ≤ (log 2)⁻¹ * (2 / q.totient)), div_eq_inv_mul 2 (log 2)]
    exact mul_le_mul_of_nonneg_left (div_le_self (by norm_num : (0 : ℝ) ≤ 2) hm) (by positivity)
  · exact integral_bound le_rfl hs (by positivity) _ (fun _ ht ↦ crude _ ht.1)
  · exact integral_bound hs hu hd _ h

end Chebyshev
