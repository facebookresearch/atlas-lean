/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary mean square for Dirichlet polynomials

The off-diagonal integral is bounded by the reciprocal spacing of logarithms,
then summed by rows. This elementary bound does not supply the spectral saving
in the long-product range of the twisted fourth moment.
-/

noncomputable section

namespace MetaMathlibExt.DirichletPolynomial

open Finset MeasureTheory
open scoped ComplexConjugate

/-- **Finite Dirichlet polynomial on a vertical line.** For $N$ a natural number,
complex coefficients $c_1,\ldots,c_N$ and real $t$, the value is
$\sum_{n=1}^N c_n\exp(-it\log n)$. The coefficients may include the weight
$n^{-1/2}$ for evaluation on the critical line. -/
@[expose] public def value (N : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, c n * Complex.exp (-(Real.log n : ℂ) * Complex.I * t)

private def cross (c : ℕ → ℂ) (m n : ℕ) (t : ℝ) : ℂ :=
  c m * conj (c n) * Complex.exp (((Real.log n - Real.log m : ℝ) : ℂ) * Complex.I * t)

private theorem expand_sq (N : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ((‖value N c t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cross c m n t := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold value
  rw [map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold cross
  rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem log_spacing {m n N : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ N) :
    (↑(n - m : ℕ) : ℝ) ≤ N * (Real.log n - Real.log m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (hm.trans hmn)
  have h := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at h
  have hdiff : 0 < Real.log n - Real.log m := sub_pos.mpr
    (Real.log_lt_log hm' (by exact_mod_cast hmn))
  rw [Nat.cast_sub hmn.le]
  calc
    _ ≤ n * (Real.log n - Real.log m) := by
      have hh := mul_le_mul_of_nonneg_right h hn'.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hh
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hdiff.le

private theorem oscillatory_bound {a b y : ℝ} (hy : y ≠ 0) :
    ‖∫ t in a..b, Complex.exp ((y : ℂ) * Complex.I * t)‖ ≤ 2 / |y| := by
  rw [integral_exp_mul_complex (by exact mul_ne_zero (by exact_mod_cast hy) Complex.I_ne_zero),
    norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  norm_num

private def kernel (N : ℕ) (L : ℝ) (m n : ℕ) : ℝ :=
  (if m = n then L else 0) +
    2 * N * ((↑(n - m : ℕ) : ℝ)⁻¹ + (↑(m - n : ℕ) : ℝ)⁻¹)

private theorem kernel_comm (N : ℕ) (L : ℝ) (m n : ℕ) : kernel N L m n = kernel N L n m := by
  unfold kernel
  rw [add_comm ((↑(n - m : ℕ) : ℝ)⁻¹)]
  by_cases h : m = n
  · subst n
    rfl
  · simp [h, Ne.symm h]

private theorem kernel_nonneg (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (m n : ℕ) :
    0 ≤ kernel N L m n := by
  unfold kernel
  split <;> positivity

private theorem spacing_bound {m n N : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ N)
    (L : ℝ) : 2 / |Real.log n - Real.log m| ≤ kernel N L m n := by
  have hd : 0 < Real.log n - Real.log m := sub_pos.mpr
    (Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmn))
  have hnm : 0 < (↑(n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  simp only [abs_of_pos hd, kernel, hmn.ne, ite_false, zero_add, Nat.sub_eq_zero_of_le hmn.le,
    Nat.cast_zero, inv_zero, add_zero, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ hd hnm]
  linarith [log_spacing hm hmn hn]

private theorem integral_cross_le {a b : ℝ} (hab : a ≤ b) {N m n : ℕ}
    (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N) (c : ℕ → ℂ) :
    ‖∫ t in a..b, cross c m n t‖ ≤ ‖c m‖ * ‖c n‖ * kernel N (b - a) m n := by
  obtain ⟨hm₀, hm₁⟩ := mem_Icc.mp hm
  obtain ⟨hn₀, hn₁⟩ := mem_Icc.mp hn
  unfold cross
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases lt_trichotomy m n with h | h | h
  · have hlog := Real.log_lt_log (show 0 < (m : ℝ) by exact_mod_cast hm₀) (by exact_mod_cast h :
        (m : ℝ) < n)
    exact (oscillatory_bound (sub_pos.mpr hlog).ne').trans (spacing_bound hm₀ h hn₁ _)
  · subst n
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
    simp [kernel]
  · have hlog := Real.log_lt_log (show 0 < (n : ℝ) by exact_mod_cast hn₀) (by exact_mod_cast h :
        (n : ℝ) < m)
    refine (oscillatory_bound (sub_neg.mpr hlog).ne).trans ?_
    rw [abs_sub_comm, kernel_comm]
    exact spacing_bound hn₀ h hm₁ _

private theorem harmonic_row {N : ℕ} (f : ℕ → ℕ) (hf : ∀ n ∈ Icc 1 N, f n ≤ N)
    (hinj : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, f i ≠ 0 → f i = f j → i = j) :
    (∑ n ∈ Icc 1 N, (f n : ℝ)⁻¹) ≤ 1 + Real.log N := by
  let S := (Icc 1 N).filter (fun i => f i ≠ 0)
  have hs : (∑ i ∈ Icc 1 N, (f i : ℝ)⁻¹) = ∑ i ∈ S, (f i : ℝ)⁻¹ := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hi'
    by_cases h : f i = 0
    · simp [h]
    · exact (hi' (mem_filter.mpr ⟨hi, h⟩)).elim
  rw [hs]
  apply le_trans _ (harmonic_le_one_add_log N)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_le_sum_of_injOn f
  · intro i hi j hj he
    exact hinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2 he
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hm, hn⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hf i hm⟩
  · exact fun _ _ => le_rfl
  · intros
    positivity

private theorem kernel_row {N m : ℕ} (hm : m ∈ Icc 1 N) (L : ℝ) :
    ∑ n ∈ Icc 1 N, kernel N L m n ≤ L + 4 * N * (1 + Real.log N) := by
  have hm' := (mem_Icc.mp hm).2
  have h₁ := harmonic_row (N := N) (fun n => n - m)
    (fun n hn => (Nat.sub_le n m).trans (mem_Icc.mp hn).2) (by intros; omega)
  have h₂ := harmonic_row (N := N) (fun n => m - n)
    (fun n _ => (Nat.sub_le m n).trans hm') (by intros; omega)
  unfold kernel
  rw [sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hm, ← Finset.mul_sum, sum_add_distrib]
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ 2 * (N : ℝ) by positivity)
  linarith

private theorem double_sum_le (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (c : ℕ → ℂ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ‖c m‖ * ‖c n‖ * kernel N L m n) ≤
      (L + 4 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  let row := fun m n => ‖c m‖ ^ 2 * kernel N L m n
  have hrow : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, row m n) ≤
      (L + 4 * N * (1 + Real.log N)) * ∑ m ∈ Icc 1 N, ‖c m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun m hm => ?_
    dsimp [row]
    rw [← Finset.mul_sum, mul_comm _ (‖c m‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left (kernel_row hm L) (sq_nonneg _)
  have hpair (m n : ℕ) : 2 * (‖c m‖ * ‖c n‖ * kernel N L m n) ≤ row m n + row n m := by
    dsimp [row]
    rw [kernel_comm N L n m]
    have h := mul_nonneg (sq_nonneg (‖c m‖ - ‖c n‖)) (kernel_nonneg N hL m n)
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Icc 1 N) fun m _ =>
    Finset.sum_le_sum (s := Icc 1 N) fun n _ => hpair m n
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hs : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, row n m) =
      ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, row n m := Finset.sum_comm
  rw [hs] at hsum
  linarith only [hrow, hsum]

/-- **Mean-square estimate for Dirichlet polynomials.** For any real $a\le b$, natural
number $N$ and complex coefficients $c_n$, the integral over $[a,b]$ of the squared norm
of $\sum_{1\le n\le N}c_n n^{-it}$ is at most
$((b-a)+4N(1+\log N))\sum_{1\le n\le N}|c_n|^2$.
When $N=0$, both sums are empty and $\log 0$ is interpreted as zero. -/
public theorem integral_norm_sq_le (N : ℕ) (c : ℕ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, ‖value N c t‖ ^ 2) ≤
      (b - a + 4 * N * (1 + Real.log N)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  have hic (m n : ℕ) : Continuous (cross c m n) := by unfold cross; fun_prop
  have hinner (m : ℕ) :
      (∫ t in a..b, ∑ n ∈ Icc 1 N, cross c m n t) =
      ∑ n ∈ Icc 1 N, ∫ t in a..b, cross c m n t :=
    intervalIntegral.integral_finsetSum (fun n _ => (hic m n).intervalIntegrable a b)
  have hsq : (↑(∫ t in a..b, ‖value N c t‖ ^ 2) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ∫ t in a..b, cross c m n t := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [expand_sq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun m _ => hinner m
    · intro m _
      exact (continuous_finsetSum _ (fun n _ => hic m n)).intervalIntegrable _ _
  have hn : 0 ≤ ∫ t in a..b, ‖value N c t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hsq
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at hnorm
  rw [hnorm]
  apply le_trans _ (double_sum_le N (sub_nonneg.mpr hab) c)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn' => integral_cross_le hab hm hn' c)

end MetaMathlibExt.DirichletPolynomial
