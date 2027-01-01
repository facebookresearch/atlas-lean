/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Basic
public import MathlibExt.NumberTheory.GcdSumMoments.High.DyadicMoments
import MathlibExt.NumberTheory.GcdSumMoments.High.LogFourthDerivative
import Mathlib.Algebra.BigOperators.Module

/-!
# Alternating Dirichlet blocks

For integers `1 ≤ M ≤ B`, real `t` and `b ≥ 0`, the modulus of the alternating sum on
`[M,B)` is bounded by `M^(-b)` times the modulus of the unweighted sum on `[M,N)` for
some integer `M ≤ N ≤ B`. There is an absolute constant `C > 0` such that for `U ≥ 1`,
integers `1 ≤ M ≤ 4U` and `p ≥ 16`, and `b ≥ 0` with `p(1-b) = 24/7`, the moment of
order `p` on `[U/2,U]` of the block on `[M,2M)` is at most `C U (1 + log U)^71`.
-/

namespace MetaMathlibExt

open Real Finset DirichletPolynomial
open Complex (I)

noncomputable section

private lemma weighted_sum_le {N : ℕ} {C : ℝ} (w : ℕ → ℝ) (v : ℕ → ℂ)
    (hw : ∀ n, 0 ≤ w n) (hm : Antitone w)
    (hv : ∀ n ≤ N, ‖∑ i ∈ range n, v i‖ ≤ C) :
    ‖∑ i ∈ range N, w i • v i‖ ≤ w 0 * C := by
  rw [sum_range_by_parts]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg (hw _)]
  have h : ‖∑ i ∈ range (N - 1), (w (i + 1) - w i) • ∑ j ∈ range (i + 1), v j‖ ≤
      (w 0 - w (N - 1)) * C := by
    apply (norm_sum_le _ _).trans
    rw [← neg_sub, ← sum_range_sub w, ← sum_neg_distrib, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ _)))]
    exact mul_le_mul_of_nonneg_left (hv _ (by have := mem_range.mp hi; omega))
      (neg_nonneg.mpr (sub_nonpos.mpr (hm (Nat.le_succ _))))
  linarith [mul_le_mul_of_nonneg_left (hv N le_rfl) (hw (N - 1))]

private lemma alternating_term (b t : ℝ) {n : ℕ} (hn : 0 < n) :
    LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n =
      (n : ℝ) ^ (-b) • ((-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [LSeries.term_of_ne_zero hn.ne', Complex.real_smul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_neg, Complex.cpow_neg, Complex.cpow_add _ _ hn',
    Complex.cpow_def_of_ne_zero hn' ((t : ℂ) * I), Complex.ofReal_log (by positivity),
    Complex.ofReal_natCast, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
  ring_nf

/-- **Removing the decreasing weight of an alternating Dirichlet sum.** For $1≤M≤B$,
$b≥0$ and real $t$, some $N$ between $M$ and $B$ satisfies
$|\sum_{M≤n<B}(-1)^n n^{-b-it}|≤M^{-b}|\sum_{M≤n<N}(-1)^n n^{-it}|$. -/
public theorem exists_alternating_partial_sum {M B : ℕ} (hm : 1 ≤ M) (hb : M ≤ B)
    {b : ℝ} (hb₀ : 0 ≤ b) (t : ℝ) :
    ∃ N ∈ Icc M B,
      ‖∑ n ∈ Ico M B, LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖ ≤
        (M : ℝ) ^ (-b) * ‖∑ n ∈ Ico M N, (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)‖ := by
  let v (n : ℕ) := (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)
  let w (n : ℕ) := ((M + n : ℕ) : ℝ) ^ (-b)
  obtain ⟨N, hN, hmax⟩ := exists_max_image (Icc M B) (fun k => ‖∑ n ∈ Ico M k, v n‖)
    (nonempty_Icc.mpr hb)
  refine ⟨N, hN, ?_⟩
  have hw : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hb₀)
  have h := weighted_sum_le (N := B - M) (C := ‖∑ n ∈ Ico M N, v n‖)
    w (fun i => v (M + i)) (by intro; unfold w; positivity) hw (fun n hn => by
      have hx := hmax (M + n) (mem_Icc.mpr ⟨by omega, by omega⟩)
      rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hx)
  rw [sum_Ico_eq_sum_range]
  have he (i : ℕ) (_ : i ∈ range (B - M)) :
      LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) (M + i) = w i • v (M + i) :=
    alternating_term _ _ (by omega)
  rw [sum_congr rfl he]
  exact h

private def blockCoeff (M : ℕ) (b : ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ico M (2 * M) then ((n : ℝ) ^ (-b) / (M : ℝ) ^ (1 - b)) • (-1 : ℂ) ^ n else 0

private lemma scale_eq {M : ℕ} (hm : 1 ≤ M) (b : ℝ) :
    (M : ℝ) ^ (1 - b) = M * (M : ℝ) ^ (-b) := by
  rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]

private lemma block_control {M : ℕ} (hm : 1 ≤ M) {b : ℝ} (hb : 0 ≤ b) :
    Controlled (2 * M) 0 (2 / M) (blockCoeff M b) := by
  intro n hn
  have hm₀ : 0 < (M : ℝ) := by exact_mod_cast hm
  rw [pow_zero, mul_one, blockCoeff]
  split
  next h =>
    have hx : (n : ℝ) ^ (-b) ≤ (M : ℝ) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hm₀ (by exact_mod_cast (mem_Ico.mp h).1) (by linarith)
    have hn' : (n : ℝ) ≤ 2 * M := by exact_mod_cast (mem_Icc.mp hn).2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_pow, norm_neg, norm_one,
      one_pow, mul_one, scale_eq hm]
    calc
      _ ≤ 2 * M * ((M : ℝ) ^ (-b) / (M * (M : ℝ) ^ (-b))) ^ 2 := by gcongr
      _ = _ := by field_simp
  next => rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]; positivity

private lemma block_value {M : ℕ} (hm : 1 ≤ M) (b t : ℝ) :
    ‖∑ n ∈ Ico M (2 * M), LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖ =
      (M : ℝ) ^ (1 - b) * ‖value (2 * M) (blockCoeff M b) t‖ := by
  have hs : 0 < (M : ℝ) ^ (1 - b) := by positivity
  have hsub : Ico M (2 * M) ⊆ Icc 1 (2 * M) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨hm.trans hl, hu.le⟩
  rw [← Real.norm_of_nonneg hs.le, ← norm_smul, value, Finset.smul_sum]
  apply congrArg norm
  trans ∑ n ∈ Ico M (2 * M), (M : ℝ) ^ (1 - b) •
    (blockCoeff M b n * Complex.exp (-(log n : ℂ) * I * t))
  · refine sum_congr rfl fun n hn => ?_
    rw [alternating_term b t (hm.trans (mem_Ico.mp hn).1), blockCoeff, ite_eq_left hn,
      smul_mul_assoc, smul_smul, mul_div_cancel₀ _ hs.ne']
  · apply sum_subset hsub
    intro n _ hn
    rw [blockCoeff, ite_eq_right hn, zero_mul, smul_zero]

private lemma block_estimate {M : ℕ} (hm : 1 ≤ M) {b t Q : ℝ} (hb : 0 ≤ b)
    (ht : 0 < t) (hMt : M ≤ 8 * t) (hq : 1 ≤ Q) (hqm : Q ≤ M)
    (he : Q = 1 ∨ t * Q ^ 7 ≤ (M : ℝ) ^ 4) :
    ‖value (2 * M) (blockCoeff M b) t‖ ≤ 1 ∧
    ‖value (2 * M) (blockCoeff M b) t‖ ^ 2 * Q ≤ 160000 * (1 + log M) := by
  obtain ⟨N, hn, H⟩ := exists_alternating_partial_sum hm (by omega : M ≤ 2 * M) hb t
  have hn' := (mem_Icc.mp hn).2
  let v (n : ℕ) := (-1 : ℂ) ^ n * Complex.exp (-(log n : ℂ) * I * t)
  let W := ‖value (2 * M) (blockCoeff M b) t‖
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  rw [block_value hm, scale_eq hm, mul_comm (M : ℝ), mul_assoc] at H
  have hw : M * W ≤ ‖∑ n ∈ Ico M N, v n‖ := le_of_mul_le_mul_left H (by positivity)
  have ht₀ : W ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm₀
    rw [mul_one]
    apply hw.trans
    have hv (x : ℝ) : ‖Complex.exp (-(x : ℂ) * I * t)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    apply (norm_sum_le _ _).trans
    simp only [v, norm_mul, norm_pow, norm_neg, norm_one, one_pow, hv, mul_one, sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    simpa using (show N - M ≤ M by omega)
  refine ⟨ht₀, ?_⟩
  rcases he with rfl | he
  · rw [mul_one]
    have h := pow_le_one₀ (norm_nonneg _) ht₀ (n := 2)
    exact h.trans (by linarith [log_nonneg hm'])
  have H' := norm_sum_alternating_log_sq hm hn' ht hMt hq hqm he
  have H₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by unfold W; positivity) hw 2) (zero_le_one.trans hq)).trans H'
  rw [mul_pow] at H₁
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm₀)
  change (M : ℝ) ^ 2 * (W ^ 2 * Q) ≤ _
  linarith only [H₁]

private lemma exists_shift {M X : ℝ} (hm : 1 ≤ M) (hx : M ≤ X) :
    ∃ Q : ℝ, 1 ≤ Q ∧ Q ≤ M ∧ M ^ 4 ≤ X * Q ^ 7 ∧ (Q = 1 ∨ X * Q ^ 7 = M ^ 4) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hx₀ := hm₀.trans_le hx
  rcases le_total (M ^ 4) X with h | h
  · exact ⟨1, le_rfl, hm, by simpa, .inl rfl⟩
  let Q := (M ^ 4 / X) ^ ((7 : ℕ) : ℝ)⁻¹
  have he : Q ^ 7 = M ^ 4 / X := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hq₀ : 0 ≤ Q := by unfold Q; positivity
  have hq : 1 ≤ Q := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) hq₀
    rw [one_pow, he, one_le_div hx₀]
    exact h
  have hqm : Q ≤ M := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) hm₀.le
    rw [he]
    exact (div_le_self (by positivity) (hm.trans hx)).trans (pow_le_pow_right₀ hm (by decide))
  exact ⟨Q, hq, hqm, by rw [he, mul_div_cancel₀ _ hx₀.ne'], .inr (by
    rw [he, mul_div_cancel₀ _ hx₀.ne'])⟩

/-- **High moments of alternating Dirichlet blocks.** There is an absolute positive
constant $C$ such that for $1≤U$, positive integers $M≤4U$, $b≥0$ and integers $p≥16$
with $p(1-b)=24/7$, the integral over $[U/2,U]$ of the $p$-th power of the modulus
of the sum of $(-1)^n n^{-b-it}$ over $M≤n<2M$ is at most $CU(1+\log U)^{71}$. -/
public theorem integral_alternating_block_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : ℝ}, 1 ≤ U → ∀ {M : ℕ}, 1 ≤ M → M ≤ 4 * U →
      ∀ {b : ℝ}, 0 ≤ b → ∀ {p : ℕ}, 16 ≤ p → (1 - b) * p = 24 / 7 →
        (∫ t in U / 2..U, ‖∑ n ∈ Ico M (2 * M),
          LSeries.term (fun m => (-1 : ℂ) ^ m) (b + t * I) n‖ ^ p) ≤
            C * U * (1 + log U) ^ 71 := by
  refine ⟨1280 * 4 * (160000 * 4) ^ 6 * 32 ^ 65, by positivity,
    fun {U} hu {M} hm hx {b} hb {p} hp hbp => ?_⟩
  have hu₀ := zero_lt_one.trans_le hu
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hl := log_nonneg hu
  have hm₀ := zero_lt_one.trans_le hm'
  obtain ⟨Q, hq, hqm, he, he'⟩ := exists_shift hm' hx
  have hk : 1 ≤ 160000 * (1 + log M) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right (log_nonneg hm'))
  have hv := integral_high_moment_le hm hp hx hu₀.le (by linarith) hq hk he
    (block_control hm hb) (fun t ht => block_estimate hm hb (by linarith [ht.1])
      (by linarith [ht.1]) hq hqm (he'.imp_right fun h => le_trans (
        mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)) h.le))
  simp_rw [block_value hm, mul_pow, ← Real.rpow_mul_natCast hm₀.le, hbp]
  apply hv.trans
  have ha : 1 + log M ≤ 4 * (1 + log U) := by
    have h := log_le_log hm₀ hx
    rw [log_mul (by norm_num) hu₀.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hb' : 1 + log (16 * (4 * U) ^ 4) ≤ 32 * (1 + log U) := by
    rw [log_mul (by norm_num) (by positivity), log_pow, log_mul (by norm_num) hu₀.ne']
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hL := log_nonneg hm'
  have hv₀ := log_nonneg (show 1 ≤ 16 * (4 * U) ^ 4 from
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
  calc
    _ ≤ 1280 * (4 * U) * (160000 * (4 * (1 + log U))) ^ 6 * (32 * (1 + log U)) ^ 65 :=
      by gcongr
    _ = _ := by rw [← mul_assoc 160000, mul_pow, mul_pow (32 : ℝ)]; ring

end

end MetaMathlibExt
