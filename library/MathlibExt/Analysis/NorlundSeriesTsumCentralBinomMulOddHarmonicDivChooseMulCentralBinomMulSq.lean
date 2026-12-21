/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Defs
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import MathlibExt.Analysis.CentralBinomDigammaSeries
import MathlibExt.Analysis.SpecialFunctions.Gamma.HalfIntegerShifts

/-!
# A shifted central binomial series with odd harmonic numbers

We evaluate the shifted central binomial series with an odd-harmonic weight. A summable
bound on a complex disk permits differentiation of the normalized Pochhammer series.
Half-integer Gamma values identify the coefficients, and the finite initial terms give
the correction sum.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
  Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 9, identity (22)
  (primary text: arXiv:2410.22343).
-/

open Filter Finset Topology

namespace MetaMathlibExt

private noncomputable def coefficient (z : ℂ) (n : ℕ) : ℂ :=
  4 ^ n * (ascPochhammer ℂ (n + 1)).eval (-z) /
    ((n.factorial : ℂ) * ((n + 1).centralBinom : ℂ) * ((n : ℂ) + 1) ^ 2)

private lemma coefficient_succ (z : ℂ) (n : ℕ) :
    coefficient z (n + 1) = coefficient z n *
      (((n : ℂ) + 1 - z) / ((n : ℂ) + 3 / 2)) *
      (((n : ℂ) + 1) / ((n : ℂ) + 2)) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hn' : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
  have hd : (n : ℂ) + 3 / 2 ≠ 0 := by
    intro e
    have : (n : ℝ) + 3 / 2 = 0 := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ((n + 1).centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (n + 1)
  have hc' : ((n + 2).centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (n + 2)
  have hrec : ((n : ℂ) + 2) * ((n + 2).centralBinom : ℂ) =
      2 * (2 * ((n : ℂ) + 1) + 1) * ((n + 1).centralBinom : ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ (n + 1)
  unfold coefficient
  rw [ascPochhammer_succ_eval (n + 1), Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hn, hn', hd, hf, hc, hc']
  have hden : (n : ℂ) + 1 + 1 ≠ 0 := by convert hn' using 1; ring
  have hden' : (n : ℂ) * 2 + 3 ≠ 0 := by
    have e : (n : ℂ) * 2 + 3 = 2 * ((n : ℂ) + 3 / 2) := by ring
    rw [e]
    exact mul_ne_zero two_ne_zero hd
  field_simp [hden, hden']
  linear_combination
    -(2 * (ascPochhammer ℂ (n + 1)).eval (-z) * ((n : ℂ) + 1 - z) * ((n : ℂ) + 2)) * hrec

private lemma coefficient_differentiable (n : ℕ) :
    Differentiable ℂ (fun z ↦ coefficient z n) := by
  unfold coefficient
  fun_prop

private lemma norm_factor_bound (h n : ℕ) (hn : h ≤ n) (z : ℂ)
    (hz : ‖z - ((h : ℂ) + 1 / 2)‖ ≤ 1 / 4) :
    ‖(n : ℂ) + 1 - z‖ ≤ (n : ℝ) + 3 / 4 := by
  have hreal : 0 ≤ (n : ℝ) + 1 / 2 - h := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    ‖(n : ℂ) + 1 - z‖ =
        ‖(((n : ℝ) + 1 / 2 - h : ℝ) : ℂ) - (z - ((h : ℂ) + 1 / 2))‖ := by
      congr 1
      push_cast
      ring
    _ ≤ ‖(((n : ℝ) + 1 / 2 - h : ℝ) : ℂ)‖ + ‖z - ((h : ℂ) + 1 / 2)‖ := norm_sub_le _ _
    _ ≤ ((n : ℝ) + 1 / 2 - h) + 1 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hreal]
      exact add_le_add_right hz _
    _ ≤ (n : ℝ) + 3 / 4 := by linarith [Nat.cast_nonneg (α := ℝ) h]

private lemma coefficient_tail_step (h n : ℕ) (hn : h ≤ n) (z : ℂ)
    (hz : ‖z - ((h : ℂ) + 1 / 2)‖ ≤ 1 / 4) :
    ‖coefficient z (n + 1)‖ ^ 2 * ((n : ℝ) + 2) ^ 3 ≤
      ‖coefficient z n‖ ^ 2 * ((n : ℝ) + 1) ^ 3 := by
  have hx : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbound := norm_factor_bound h n hn z hz
  have hrat : ((n : ℝ) + 3 / 4) ^ 2 * ((n : ℝ) + 2) ≤
      ((n : ℝ) + 3 / 2) ^ 2 * ((n : ℝ) + 1) := by nlinarith [sq_nonneg (n : ℝ)]
  rw [coefficient_succ, norm_mul, norm_mul, norm_div, norm_div]
  have hnorm (a : ℝ) (ha : 0 ≤ a) : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha]
  have h₁ : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  have h₂ : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
    rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm _ (by positivity)
  have h₃ : ‖(n : ℂ) + 3 / 2‖ = (n : ℝ) + 3 / 2 := by
    rw [show (n : ℂ) + 3 / 2 = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm _ (by positivity)
  rw [h₁, h₂, h₃]
  calc
    _ ≤ (‖coefficient z n‖ * (((n : ℝ) + 3 / 4) / ((n : ℝ) + 3 / 2)) *
        (((n : ℝ) + 1) / ((n : ℝ) + 2))) ^ 2 * ((n : ℝ) + 2) ^ 3 := by gcongr
    _ ≤ _ := by
      have hden : 0 < ((n : ℝ) + 3 / 2) ^ 2 := by positivity
      field_simp
      nlinarith [mul_nonneg (sq_nonneg ‖coefficient z n‖) (sub_nonneg.mpr hrat)]

private lemma coefficient_uniform_bound (h : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ z : ℂ,
      ‖z - ((h : ℂ) + 1 / 2)‖ ≤ 1 / 4 → ‖coefficient z n‖ ≤ u n := by
  let f (z : ℂ) : ℝ := ∑ n ∈ range (h + 1),
    ‖coefficient z n‖ ^ 2 * ((n : ℝ) + 1) ^ 3
  have hf : Continuous f := by
    unfold f
    exact continuous_finsetSum _ fun n _ ↦
      (((coefficient_differentiable n).continuous.norm).pow 2).mul continuous_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall ((h : ℂ) + 1 / 2) (1 / 4)).exists_bound_of_continuousOn
    hf.continuousOn
  have hbase (n : ℕ) (hn : n ≤ h) (z : ℂ)
      (hz : ‖z - ((h : ℂ) + 1 / 2)‖ ≤ 1 / 4) :
      ‖coefficient z n‖ ^ 2 * ((n : ℝ) + 1) ^ 3 ≤ C := by
    have hmem : z ∈ Metric.closedBall ((h : ℂ) + 1 / 2) (1 / 4) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hnonneg : 0 ≤ f z := sum_nonneg fun _ _ ↦ by positivity
    have hc := hC z hmem
    rw [Real.norm_of_nonneg hnonneg] at hc
    exact (single_le_sum (fun i _ ↦ by positivity) (mem_range.mpr (by omega))).trans hc
  have htotal (n : ℕ) (z : ℂ)
      (hz : ‖z - ((h : ℂ) + 1 / 2)‖ ≤ 1 / 4) :
      ‖coefficient z n‖ ^ 2 * ((n : ℝ) + 1) ^ 3 ≤ C := by
    induction n with
    | zero => exact hbase 0 (Nat.zero_le h) z hz
    | succ n ih =>
      by_cases hn : n < h
      · exact hbase (n + 1) (by omega) z hz
      · simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using
          (coefficient_tail_step h n (by omega) z hz).trans ih
  let u (n : ℕ) : ℝ := Real.sqrt C * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  refine ⟨u, hs.mul_left _, fun n z hz ↦ ?_⟩
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hbound : ‖coefficient z n‖ ^ 2 ≤ C / ((n : ℝ) + 1) ^ 3 :=
    (le_div_iff₀ (by positivity)).2 (htotal n z hz)
  have heq : Real.sqrt (C / ((n : ℝ) + 1) ^ 3) = u n := by
    rw [Real.sqrt_div' _ (by positivity)]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    dsimp [u]
    norm_num
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    rw [← Real.sqrt_eq_rpow]
  exact heq ▸ Real.le_sqrt_of_sq_le hbound

private lemma coefficient_tsum_near_half (h : ℕ) (z : ℂ)
    (hz : ‖z - ((h : ℂ) + 1 / 2)‖ < 1 / 4) :
    ∑' n : ℕ, coefficient z n =
      -(Complex.digamma (z + 1 / 2) - Complex.digamma (1 / 2)) / 4 := by
  have hre : |z.re - ((h : ℝ) + 1 / 2)| < 1 / 4 := by
    have := (Complex.abs_re_le_norm (z - ((h : ℂ) + 1 / 2))).trans_lt hz
    simpa using this
  have hpos : 0 < z.re := by
    have := (abs_lt.mp hre).1
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have hnat (m : ℕ) : z ≠ m := by
    intro e
    have ere : z.re = m := by simpa using congrArg Complex.re e
    have hm : h < m := by
      exact_mod_cast (by rw [← ere]; linarith [(abs_lt.mp hre).1] : (h : ℝ) < m)
    have hm' : m < h + 1 := by
      exact_mod_cast (by rw [← ere]; linarith [(abs_lt.mp hre).2] : (m : ℝ) < (h : ℝ) + 1)
    omega
  have hneg (m : ℕ) : -z ≠ -(m : ℂ) := fun e ↦ hnat m (neg_inj.mp e)
  have hg : Complex.Gamma (-z) ≠ 0 := Complex.Gamma_ne_zero hneg
  have hg' : Complex.Gamma (z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m e
    have : z.re + 1 = -(m : ℝ) := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp (n : ℕ) :
      (4 : ℂ) ^ n * (Complex.Gamma (z + 1) * Complex.Gamma (n - z + 1) / n.factorial) /
          (((n + 1).centralBinom : ℂ) * ((n : ℂ) + 1) ^ 2) =
        (Complex.Gamma (z + 1) * Complex.Gamma (-z)) * coefficient z n := by
    have hshift := Complex.Gamma_add_nat_div_Gamma_eq (-z) (n := n + 1) hneg
    have e : -z + (n + 1 : ℕ) = (n : ℂ) - z + 1 := by push_cast; ring
    rw [e] at hshift
    have hval := (div_eq_iff hg).1 hshift
    rw [hval]
    unfold coefficient
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hsum := tsum_four_pow_div_binom_mul_centralBinom_mul_sq hnat (by linarith : -1 / 2 < z.re)
  simp_rw [hp] at hsum
  rw [tsum_mul_left] at hsum
  have href := Complex.Gamma_mul_Gamma_one_sub (-z)
  rw [sub_neg_eq_add, add_comm 1 z, mul_neg, Complex.sin_neg, div_neg] at href
  have hright : Real.pi / 4 * (Complex.digamma (z + 1 / 2) - Complex.digamma (1 / 2)) /
        Complex.sin (Real.pi * z) =
      (Complex.Gamma (z + 1) * Complex.Gamma (-z)) *
        (-(Complex.digamma (z + 1 / 2) - Complex.digamma (1 / 2)) / 4) := by
    rw [mul_comm (Complex.Gamma (z + 1)), href]
    ring
  exact mul_left_cancel₀ (mul_ne_zero hg' hg) (hsum.trans hright)

private lemma coefficient_deriv_hasSum (h : ℕ) :
    HasSum (fun n : ℕ ↦ deriv (fun z : ℂ ↦ coefficient z n) ((h : ℂ) + 1 / 2))
      (-deriv Complex.digamma ((h : ℂ) + 1) / 4) := by
  obtain ⟨u, hu, hbound⟩ := coefficient_uniform_bound h
  let U := Metric.ball ((h : ℂ) + 1 / 2) (1 / 4)
  have hU : IsOpen U := Metric.isOpen_ball
  have hmem : (h : ℂ) + 1 / 2 ∈ U := Metric.mem_ball_self (by norm_num)
  have hs := Complex.hasSum_deriv_of_summable_norm hu
    (fun n ↦ (coefficient_differentiable n).differentiableOn) hU
    (fun n z hz ↦ hbound n z
      ((by simpa only [U, Metric.mem_ball, dist_eq_norm] using hz :
        ‖z - ((h : ℂ) + 1 / 2)‖ < 1 / 4).le)) hmem
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, coefficient z n) =ᶠ[𝓝 ((h : ℂ) + 1 / 2)]
      (fun z ↦ -(Complex.digamma (z + 1 / 2) - Complex.digamma (1 / 2)) / 4) := by
    filter_upwards [hU.mem_nhds hmem] with z hz
    exact coefficient_tsum_near_half h z (by simpa only [U, Metric.mem_ball, dist_eq_norm] using hz)
  have hne (m : ℕ) : (h : ℂ) + 1 ≠ -(m : ℂ) := by
    intro e
    have : (h : ℝ) + 1 = -(m : ℝ) := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) m]
  have hd := (Complex.analyticAt_digamma ((h : ℂ) + 1) hne).differentiableAt.hasDerivAt
  have hadd : ((h : ℂ) + 1 / 2) + 1 / 2 = (h : ℂ) + 1 := by ring
  have hd' : HasDerivAt Complex.digamma (deriv Complex.digamma ((h : ℂ) + 1))
      (((h : ℂ) + 1 / 2) + 1 / 2) := by rw [hadd]; exact hd
  have hf := (hd'.comp ((h : ℂ) + 1 / 2)
    ((hasDerivAt_id _).add_const (1 / 2))).sub_const (Complex.digamma (1 / 2))
  have hderiv : HasDerivAt
      (fun z : ℂ ↦ -(Complex.digamma (z + 1 / 2) - Complex.digamma (1 / 2)) / 4)
      (-deriv Complex.digamma ((h : ℂ) + 1) / 4) ((h : ℂ) + 1 / 2) := by
    simpa [Function.comp_def] using hf.neg.div_const 4
  rw [heq.deriv_eq, hderiv.deriv] at hs
  exact hs

private lemma trigamma_nat_add_two (h : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / ((j : ℂ) + h + 2) ^ 2)
      (deriv Complex.digamma ((h : ℂ) + 2)) := by
  let r : ℂ := (h : ℂ) + 2
  let U := Metric.ball r (1 / 4)
  have hre (s : ℂ) (hs : s ∈ U) : 1 < s.re := by
    have hnorm : ‖s - r‖ < 1 / 4 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hs
    have habs := (Complex.abs_re_le_norm (s - r)).trans_lt hnorm
    simp only [Complex.sub_re, r, Complex.add_re, Complex.natCast_re] at habs
    norm_num at habs
    linarith [(abs_lt.mp habs).1, Nat.cast_nonneg (α := ℝ) h]
  have hne (j : ℕ) (s : ℂ) (hs : s ∈ U) : (j : ℂ) + s ≠ 0 := by
    intro e
    have : (j : ℝ) + s.re = 0 := by simpa using congrArg Complex.re e
    linarith [hre s hs, Nat.cast_nonneg (α := ℝ) j]
  have hbound (j : ℕ) (s : ℂ) (hs : s ∈ U) :
      ‖Complex.digammaSeriesTerm j s‖ ≤ ((h : ℝ) + 2) / ((j : ℝ) + 1) ^ 2 := by
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    have heq : Complex.digammaSeriesTerm j s =
        (s - 1) / (((j : ℂ) + 1) * ((j : ℂ) + s)) := by
      unfold Complex.digammaSeriesTerm
      field_simp [hj, hne j s hs]
      ring
    have hnum : ‖s - 1‖ ≤ (h : ℝ) + 2 := by
      have hnorm : ‖s - r‖ < 1 / 4 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hs
      have hr : ‖r - 1‖ = (h : ℝ) + 1 := by
        dsimp [r]
        rw [show (h : ℂ) + 2 - 1 = (((h : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have := norm_sub_le s r
      have hsplit : s - 1 = (s - r) + (r - 1) := by ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by rw [hr]; linarith)
    have hden : (j : ℝ) + 1 ≤ ‖(j : ℂ) + s‖ := by
      have := Complex.re_le_norm ((j : ℂ) + s)
      simp only [Complex.add_re, Complex.natCast_re] at this
      linarith [hre s hs]
    rw [heq, norm_div, norm_mul, show ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ], pow_two]
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))
  have hu : Summable (fun j : ℕ ↦ ((h : ℝ) + 2) / ((j : ℝ) + 1) ^ 2) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      Real.summable_one_div_add_nat_succ_sq.mul_left ((h : ℝ) + 2)
  have hf (j : ℕ) : DifferentiableOn ℂ (Complex.digammaSeriesTerm j) U := by
    intro s hs
    unfold Complex.digammaSeriesTerm
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := exact hne j s hs)
  have hmem : r ∈ U := Metric.mem_ball_self (by norm_num)
  have hsum := Complex.hasSum_deriv_of_summable_norm hu hf Metric.isOpen_ball hbound hmem
  have heq : (fun s : ℂ ↦ ∑' j : ℕ, Complex.digammaSeriesTerm j s) =ᶠ[𝓝 r]
      (fun s ↦ Complex.digamma s + (Real.eulerMascheroniConstant : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with s hs
    exact (Complex.hasSum_digamma_series s (hre s hs)).tsum_eq
  have hneg (m : ℕ) : r ≠ -(m : ℂ) := by
    intro e
    have : (h : ℝ) + 2 = -(m : ℝ) := by simpa [r] using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) m]
  have hd := (Complex.analyticAt_digamma r hneg).differentiableAt.hasDerivAt
  rw [heq.deriv_eq, (hd.add_const (Real.eulerMascheroniConstant : ℂ)).deriv] at hsum
  have hterm (j : ℕ) : deriv (Complex.digammaSeriesTerm j) r = 1 / ((j : ℂ) + r) ^ 2 := by
    have ht := (((hasDerivAt_id r).const_add (j : ℂ)).inv (hne j r hmem)).const_sub
      (1 / ((j : ℂ) + 1))
    have ht' : HasDerivAt (Complex.digammaSeriesTerm j) (1 / ((j : ℂ) + r) ^ 2) r := by
      unfold Complex.digammaSeriesTerm
      convert ht using 1 <;> simp only [id_eq, Pi.inv_apply, one_div, neg_div, neg_neg]
    exact ht'.deriv
  simpa only [hterm, r, add_assoc] using hsum

private lemma trigamma_nat_add_one (h : ℕ) :
    deriv Complex.digamma ((h : ℂ) + 1) =
      (Real.pi : ℂ) ^ 2 / 6 - ∑ j ∈ range h, 1 / ((j : ℂ) + 1) ^ 2 := by
  have hne (k m : ℕ) : (k : ℂ) + 1 ≠ -(m : ℂ) := by
    intro e
    have : (k : ℝ) + 1 = -(m : ℝ) := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hzero : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast h.succ_ne_zero
  have hd := (Complex.analyticAt_digamma ((h : ℂ) + 1) (hne h)).differentiableAt.hasDerivAt
  have hne' : ∀ m : ℕ, (h : ℂ) + 1 + 1 ≠ -(m : ℂ) := by
    simpa only [Nat.cast_succ] using hne (h + 1)
  have hd' := (Complex.analyticAt_digamma ((h : ℂ) + 1 + 1) hne').differentiableAt.hasDerivAt
  have hleft : HasDerivAt (fun s : ℂ ↦ Complex.digamma (s + 1))
      (deriv Complex.digamma ((h : ℂ) + 2)) ((h : ℂ) + 1) := by
    simpa [Function.comp_def, add_assoc, one_add_one_eq_two] using
      hd'.comp ((h : ℂ) + 1) ((hasDerivAt_id ((h : ℂ) + 1)).add_const (1 : ℂ))
  have hright : HasDerivAt (fun s : ℂ ↦ Complex.digamma s + s⁻¹)
      (deriv Complex.digamma ((h : ℂ) + 1) - 1 / ((h : ℂ) + 1) ^ 2)
      ((h : ℂ) + 1) := by
    convert hd.add ((hasDerivAt_id ((h : ℂ) + 1)).inv hzero) using 1
    · ext s
      rfl
    · simp only [id_eq, neg_div]
      exact sub_eq_add_neg _ _
  have heq : (fun s : ℂ ↦ Complex.digamma (s + 1)) =ᶠ[𝓝 ((h : ℂ) + 1)]
      (fun s : ℂ ↦ Complex.digamma s + s⁻¹) := by
    have hnhds : {s : ℂ | 0 < s.re} ∈ 𝓝 ((h : ℂ) + 1) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.natCast_re, Complex.one_re]
        positivity)
    filter_upwards [hnhds] with s hs
    apply Complex.digamma_apply_add_one
    intro m e
    have : s.re = -(m : ℝ) := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep := hleft.deriv.symm.trans (heq.deriv_eq.trans hright.deriv)
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    simpa using Complex.hasSum_ofReal.mpr hasSum_zeta_two
  have htail := (hasSum_nat_add_iff' (h + 2)).2 hzeta
  have hsum : (∑ j ∈ range (h + 2), (1 : ℂ) / (j : ℂ) ^ 2) =
      ∑ j ∈ range (h + 1), 1 / ((j : ℂ) + 1) ^ 2 := by
    rw [show h + 2 = (h + 1) + 1 by omega, sum_range_succ']
    simp only [Nat.cast_zero, zero_pow two_ne_zero, div_zero, add_zero, Nat.cast_succ]
  have hval : deriv Complex.digamma ((h : ℂ) + 2) =
      (Real.pi : ℂ) ^ 2 / 6 - ∑ j ∈ range (h + 1), 1 / ((j : ℂ) + 1) ^ 2 := by
    apply (trigamma_nat_add_two h).unique
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, hsum] using htail
  rw [hval, sum_range_succ] at hstep
  linear_combination -hstep

private lemma coefficient_hasDerivAt (z : ℂ) (hz : ∀ m : ℕ, z ≠ m) (n : ℕ) :
    HasDerivAt (fun w : ℂ ↦ coefficient w n)
      (coefficient z n * ∑ j ∈ range (n + 1), 1 / (z - (j : ℂ))) z := by
  induction n with
  | zero =>
    have heq : (fun w : ℂ ↦ coefficient w 0) = (fun w : ℂ ↦ -w / 2) := by
      ext w
      norm_num [coefficient, Nat.centralBinom, Nat.choose]
    have hzero : z ≠ 0 := by simpa using hz 0
    have ht : HasDerivAt (fun w : ℂ ↦ coefficient w 0) (-1 / 2) z := by
      rw [heq]
      simpa using ((hasDerivAt_id z).neg.div_const 2)
    convert ht using 1
    rw [congrFun heq z]
    norm_num [sum_range_succ]
    field_simp [hzero]
  | succ n ih =>
    have hd : (n : ℂ) + 3 / 2 ≠ 0 := by
      intro e
      have : (n : ℝ) + 3 / 2 = 0 := by simpa using congrArg Complex.re e
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz' : z - ((n : ℂ) + 1) ≠ 0 := sub_ne_zero.mpr (by simpa using hz (n + 1))
    have hratio : HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + 1 - w) / ((n : ℂ) + 3 / 2))
        (-1 / ((n : ℂ) + 3 / 2)) z := by
      simpa using ((hasDerivAt_id z).const_sub ((n : ℂ) + 1)).div_const ((n : ℂ) + 3 / 2)
    have heq : (fun w : ℂ ↦ coefficient w (n + 1)) =ᶠ[𝓝 z]
        (fun w : ℂ ↦ coefficient w n * (((n : ℂ) + 1 - w) / ((n : ℂ) + 3 / 2)) *
          (((n : ℂ) + 1) / ((n : ℂ) + 2))) := Eventually.of_forall fun w ↦ coefficient_succ w n
    have ht := ((ih.mul hratio).mul_const (((n : ℂ) + 1) / ((n : ℂ) + 2))).congr_of_eventuallyEq heq
    convert ht using 1
    rw [coefficient_succ, sum_range_succ, Nat.cast_succ]
    field_simp [hd, hz']
    ring

private lemma odd_reciprocal_reverse (k : ℕ) :
    ∑ j ∈ range k, 1 / ((k : ℂ) - 1 / 2 - j) =
      2 * ∑ j ∈ range k, 1 / (2 * (j : ℂ) + 1) := by
  rw [← sum_range_reflect (fun j : ℕ ↦ 1 / ((k : ℂ) - 1 / 2 - j)) k, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j < k := mem_range.mp hj
  have heq : (k : ℂ) - 1 / 2 - (k - 1 - j : ℕ) = (2 * (j : ℂ) + 1) / 2 := by
    rw [Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
    ring
  rw [heq, one_div_div]
  ring

private lemma odd_reciprocal_tail (h n : ℕ) :
    ∑ j ∈ range (n + h + 1), 1 / ((h : ℂ) + 1 / 2 - j) =
      2 * ((∑ j ∈ range (h + 1), 1 / (2 * (j : ℂ) + 1)) -
        ∑ j ∈ range n, 1 / (2 * (j : ℂ) + 1)) := by
  rw [show n + h + 1 = (h + 1) + n by omega, sum_range_add]
  have hhead : (∑ j ∈ range (h + 1), 1 / ((h : ℂ) + 1 / 2 - j)) =
      2 * ∑ j ∈ range (h + 1), 1 / (2 * (j : ℂ) + 1) := by
    have e : (h : ℂ) + 1 / 2 = (h + 1 : ℕ) - 1 / 2 := by push_cast; ring
    rw [e]
    exact odd_reciprocal_reverse (h + 1)
  rw [hhead]
  have htail : (∑ j ∈ range n, 1 / ((h : ℂ) + 1 / 2 - (h + 1 + j : ℕ))) =
      -2 * ∑ j ∈ range n, 1 / (2 * (j : ℂ) + 1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have e : (h : ℂ) + 1 / 2 - (h + 1 + j : ℕ) = -(2 * (j : ℂ) + 1) / 2 := by
      push_cast
      ring
    rw [e, one_div_div, div_neg]
    ring
  rw [htail]
  ring

private lemma odd_reciprocal_initial (h m : ℕ) (hm : m < h) :
    ∑ j ∈ range (m + 1), 1 / ((h : ℂ) + 1 / 2 - j) =
      2 * ((∑ j ∈ range (h + 1), 1 / (2 * (j : ℂ) + 1)) -
        ∑ j ∈ range (h - m), 1 / (2 * (j : ℂ) + 1)) := by
  have hfull := odd_reciprocal_reverse (h + 1)
  have hsplit : h + 1 = (m + 1) + (h - m) := by omega
  have htail : (∑ j ∈ range (h - m), 1 / ((h : ℂ) + 1 / 2 - (m + 1 + j : ℕ))) =
      2 * ∑ j ∈ range (h - m), 1 / (2 * (j : ℂ) + 1) := by
    convert odd_reciprocal_reverse (h - m) using 1
    apply sum_congr rfl
    intro j _
    congr 1
    rw [Nat.cast_sub (by omega : m ≤ h)]
    push_cast
    ring
  have hfull' : (∑ j ∈ range (h + 1), 1 / ((h : ℂ) + 1 / 2 - j)) =
      2 * ∑ j ∈ range (h + 1), 1 / (2 * (j : ℂ) + 1) := by
    have e : (h + 1 : ℕ) - (1 / 2 : ℂ) = (h : ℂ) + 1 / 2 := by push_cast; ring
    simpa only [e] using hfull
  rw [hsplit, sum_range_add, htail] at hfull'
  rw [← hsplit] at hfull'
  linear_combination hfull'

private lemma gamma_nat_half (n : ℕ) :
    Complex.Gamma ((n : ℂ) + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) * (n.centralBinom : ℂ) * (n.factorial : ℂ) / 4 ^ n := by
  have hne (m : ℕ) : (n : ℂ) ≠ -((m : ℂ) + 1) := by
    intro e
    have : (n : ℝ) = -((m : ℝ) + 1) := by simpa using congrArg Complex.re e
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have h := Gamma_add_half_and_Gamma_half_sub_nat.1 (n : ℂ) hne
  have he : (2 : ℂ) * n = (2 * n : ℕ) := by push_cast; rfl
  have hpow : (2 : ℂ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [he, Complex.cpow_natCast, hpow, Complex.Gamma_nat_eq_factorial (2 * n),
    Complex.Gamma_nat_eq_factorial n] at h
  have hfact : ((2 * n).factorial : ℂ) =
      (n.centralBinom : ℂ) * (n.factorial : ℂ) * n.factorial := by
    have hf := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n by omega] at hf
    exact_mod_cast hf.symm
  rw [hfact] at h
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_div_cancel_right₀ _ hf] at h
  exact h.trans (by ring)

private lemma half_point_ne_nat (h m : ℕ) : (h : ℂ) + 1 / 2 ≠ (m : ℂ) := by
  intro e
  have : (h : ℝ) + 1 / 2 = (m : ℝ) := by simpa using congrArg Complex.re e
  have hm : h < m := by exact_mod_cast (by linarith : (h : ℝ) < m)
  have hm' : m < h + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (h : ℝ) + 1)
  omega

private lemma coefficient_tail_value (h n : ℕ) :
    coefficient ((h : ℂ) + 1 / 2) (n + h) =
      ((-1) ^ (h + 1) * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ) / 4) *
        (n.centralBinom : ℂ) /
        (((n + h).choose h : ℂ) * ((n + h + 1).centralBinom : ℂ) * ((n : ℂ) + h + 1) ^ 2) := by
  have hneg (m : ℕ) : -((h : ℂ) + 1 / 2) ≠ -(m : ℂ) :=
    fun e ↦ half_point_ne_nat h m (neg_inj.mp e)
  have hshift := Complex.Gamma_add_nat_div_Gamma_eq (-((h : ℂ) + 1 / 2))
    (n := n + h + 1) hneg
  have heq : -((h : ℂ) + 1 / 2) + (n + h + 1 : ℕ) = (n : ℂ) + 1 / 2 := by
    push_cast
    ring
  rw [heq] at hshift
  have hden : -((h : ℂ) + 1 / 2) = 1 / 2 - (h + 1 : ℕ) := by push_cast; ring
  have hg := Gamma_add_half_and_Gamma_half_sub_nat.2 (h + 1)
  have hp : (2 : ℂ) ^ (2 * (h + 1)) = 4 ^ (h + 1) := by rw [pow_mul]; norm_num
  rw [hp, ← Nat.centralBinom] at hg
  unfold coefficient
  rw [← hshift, gamma_nat_half, hden, hg]
  have hfact : ((n + h).factorial : ℂ) =
      ((n + h).choose h : ℂ) * (n.factorial : ℂ) * h.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n h).symm
  rw [hfact, Nat.factorial_succ]
  push_cast
  rw [pow_add, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, inv_one]
  have hroot : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hhf : (h.factorial : ℂ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
  have hC : ((h + 1).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (h + 1)
  have hchoose : ((n + h).choose h : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left h n)).ne'
  have hcn : ((n + h + 1).centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast Nat.centralBinom_ne_zero (n + h + 1)
  have hn : (n : ℂ) + h + 1 ≠ 0 := by exact_mod_cast (n + h).succ_ne_zero
  have hh : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast h.succ_ne_zero
  field_simp [hroot, hf, hhf, hC, hchoose, hcn, hn, hh]
  have heven : (-1 : ℂ) ^ (h * 2) = 1 := by rw [mul_comm h 2, pow_mul]; norm_num
  ring_nf
  simp only [heven, mul_one]

private lemma coefficient_initial_value (h m : ℕ) (hm : m < h) :
    coefficient ((h : ℂ) + 1 / 2) m =
      ((-1) ^ (h + 1) * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ) / 4) *
        ((-1) ^ (h - m) * (h.choose m : ℂ)) /
        (((h - m).centralBinom : ℂ) * ((m + 1).centralBinom : ℂ) * ((m : ℂ) + 1) ^ 2) := by
  have hneg (k : ℕ) : -((h : ℂ) + 1 / 2) ≠ -(k : ℂ) :=
    fun e ↦ half_point_ne_nat h k (neg_inj.mp e)
  have hshift := Complex.Gamma_add_nat_div_Gamma_eq (-((h : ℂ) + 1 / 2)) (n := m + 1) hneg
  have heq : -((h : ℂ) + 1 / 2) + (m + 1 : ℕ) = 1 / 2 - (h - m : ℕ) := by
    rw [Nat.cast_sub (by omega : m ≤ h)]
    push_cast
    ring
  rw [heq] at hshift
  have hden : -((h : ℂ) + 1 / 2) = 1 / 2 - (h + 1 : ℕ) := by push_cast; ring
  have hg := Gamma_add_half_and_Gamma_half_sub_nat.2 (h + 1)
  have hg' := Gamma_add_half_and_Gamma_half_sub_nat.2 (h - m)
  have hp (k : ℕ) : (2 : ℂ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  rw [hp, ← Nat.centralBinom] at hg hg'
  unfold coefficient
  rw [← hshift, hden, hg, hg']
  have hfact : (h.factorial : ℂ) =
      (h.choose m : ℂ) * (m.factorial : ℂ) * (h - m).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ h)).symm
  rw [Nat.factorial_succ]
  push_cast
  rw [hfact]
  rw [pow_succ (4 : ℂ) h]
  have hpow : (4 : ℂ) ^ h = 4 ^ m * 4 ^ (h - m) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ h)]
  rw [hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hroot : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hhf : ((h - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (h - m).factorial_ne_zero
  have hC : ((h + 1).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (h + 1)
  have hC' : ((h - m).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (h - m)
  have hchoose : (h.choose m : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : m ≤ h)).ne'
  have hcn : ((m + 1).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (m + 1)
  have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have hh : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast h.succ_ne_zero
  field_simp [hroot, hf, hhf, hC, hC', hchoose, hcn, hn, hh]
  have heven : (-1 : ℂ) ^ (h * 2) = 1 := by rw [mul_comm h 2, pow_mul]; norm_num
  ring_nf
  simp only [heven]

private lemma shifted_series_complex (h : ℕ) :
    ∑' n : ℕ, (n.centralBinom : ℂ) * (∑ j ∈ range n, 1 / (2 * (j : ℂ) + 1)) /
        (((n + h).choose h : ℂ) * ((n + h + 1).centralBinom : ℂ) * ((n : ℂ) + h + 1) ^ 2) =
      -((-1) ^ h * ((Real.pi : ℂ) ^ 2 / 6 - ∑ j ∈ range h, 1 / ((j : ℂ) + 1) ^ 2) /
          (2 * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ))) +
        (-1) ^ h * ((harmonic h : ℂ) + 2 * (Real.log 2 : ℂ)) /
            (((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ)) *
          ∑ j ∈ range (h + 1), 1 / (2 * (j : ℂ) + 1) -
        ∑ n ∈ range h, (-1) ^ (h - n) * (h.choose n : ℂ) /
            (((h - n).centralBinom : ℂ) * ((n + 1).centralBinom : ℂ)) *
          (∑ j ∈ range (h - n), 1 / (2 * (j : ℂ) + 1)) / ((n : ℂ) + 1) ^ 2 := by
  let z : ℂ := (h : ℂ) + 1 / 2
  let K : ℂ := (-1) ^ (h + 1) * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ) / 4
  let O (n : ℕ) : ℂ := ∑ j ∈ range n, 1 / (2 * (j : ℂ) + 1)
  let U (n : ℕ) : ℂ := (n.centralBinom : ℂ) /
    (((n + h).choose h : ℂ) * ((n + h + 1).centralBinom : ℂ) * ((n : ℂ) + h + 1) ^ 2)
  let A : ℂ := (harmonic h : ℂ) + 2 * (Real.log 2 : ℂ)
  let B : ℂ := (Real.pi : ℂ) ^ 2 / 6 - ∑ j ∈ range h, 1 / ((j : ℂ) + 1) ^ 2
  let R (n : ℕ) : ℂ := (-1) ^ (h - n) * (h.choose n : ℂ) /
    (((h - n).centralBinom : ℂ) * ((n + 1).centralBinom : ℂ)) * O (h - n) / ((n : ℂ) + 1) ^ 2
  have hh : (h : ℂ) + 1 ≠ 0 := by exact_mod_cast h.succ_ne_zero
  have hc : ((h + 1).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (h + 1)
  have hK : K ≠ 0 := by
    dsimp [K]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hh) hc) (by norm_num)
  obtain ⟨u, hu, hbound⟩ := coefficient_uniform_bound h
  have hs : Summable (fun n : ℕ ↦ coefficient z n) :=
    (Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ hbound n z (by simp [z])) hu).of_norm
  have hsum : ∑' n : ℕ, coefficient z n = -A / 4 := by
    have hs' := coefficient_tsum_near_half h z (by simp [z])
    have hadd : z + 1 / 2 = (h : ℂ) + 1 := by dsimp [z]; ring
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using
        (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [hadd, Complex.digamma_nat_add_one, Complex.digamma_one_half, hlog] at hs'
    exact hs'.trans (by dsimp [A]; ring)
  have htail := (hasSum_nat_add_iff' h).2 hs.hasSum
  rw [hsum] at htail
  have hU : HasSum U ((-A / 4 - ∑ n ∈ range h, coefficient z n) / K) := by
    apply (htail.div_const K).congr_fun
    intro n
    dsimp [U, z, K]
    rw [coefficient_tail_value]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hD : HasSum (fun n : ℕ ↦ deriv (fun w : ℂ ↦ coefficient w n) z) (-B / 4) := by
    simpa only [z, B, trigamma_nat_add_one] using coefficient_deriv_hasSum h
  have hDtail := (hasSum_nat_add_iff' h).2 hD
  have hDt (n : ℕ) : deriv (fun w : ℂ ↦ coefficient w (n + h)) z =
      2 * K * U n * (O (h + 1) - O n) := by
    rw [(coefficient_hasDerivAt z (half_point_ne_nat h) (n + h)).deriv]
    dsimp [z]
    rw [odd_reciprocal_tail, coefficient_tail_value]
    dsimp [K, U, O]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hfinite : (∑ n ∈ range h, deriv (fun w : ℂ ↦ coefficient w n) z) / (2 * K) -
      O (h + 1) * (∑ n ∈ range h, coefficient z n) / K = -∑ n ∈ range h, R n := by
    rw [sum_div, mul_sum, sum_div, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' : n < h := mem_range.mp hn
    rw [(coefficient_hasDerivAt z (half_point_ne_nat h) n).deriv]
    dsimp [z]
    rw [odd_reciprocal_initial h n hn', coefficient_initial_value h n hn']
    dsimp [K, O, R]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
    ring
  have hW : HasSum (fun n : ℕ ↦ U n * O n)
      (O (h + 1) * ((-A / 4 - ∑ n ∈ range h, coefficient z n) / K) -
        (-B / 4 - ∑ n ∈ range h, deriv (fun w : ℂ ↦ coefficient w n) z) / (2 * K)) := by
    apply ((hU.mul_left (O (h + 1))).sub (hDtail.div_const (2 * K))).congr_fun
    intro n
    rw [hDt]
    field_simp [hK]
    ring
  have hvalue : O (h + 1) * ((-A / 4 - ∑ n ∈ range h, coefficient z n) / K) -
        (-B / 4 - ∑ n ∈ range h, deriv (fun w : ℂ ↦ coefficient w n) z) / (2 * K) =
      -(O (h + 1) * A) / (4 * K) + B / (8 * K) - ∑ n ∈ range h, R n := by
    simp only [div_eq_mul_inv, mul_inv_rev] at hfinite ⊢
    linear_combination hfinite
  have hKinv : K⁻¹ = -4 * (-1) ^ h / (((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ)) := by
    apply mul_left_cancel₀ hK
    rw [mul_inv_cancel₀ hK]
    dsimp [K]
    rw [pow_succ]
    field_simp [hh, hc]
    have heven : (-1 : ℂ) ^ (h * 2) = 1 := by rw [mul_comm h 2, pow_mul]; norm_num
    ring_nf
    simp only [heven]
  rw [hvalue] at hW
  have hresult := hW.tsum_eq
  change (∑' n : ℕ, (n.centralBinom : ℂ) * O n /
    (((n + h).choose h : ℂ) * ((n + h + 1).centralBinom : ℂ) * ((n : ℂ) + h + 1) ^ 2)) =
      -((-1) ^ h * B / (2 * ((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ))) +
        (-1) ^ h * A / (((h : ℂ) + 1) * ((h + 1).centralBinom : ℂ)) * O (h + 1) -
        ∑ n ∈ range h, R n
  calc
    _ = ∑' n : ℕ, U n * O n := by
      apply tsum_congr
      intro n
      dsimp [U]
      ring
    _ = _ := hresult.trans (by
      simp only [div_eq_mul_inv, mul_inv_rev, hKinv]
      ring)

@[expose] public section

/-- **A shifted central binomial series with odd harmonic numbers.** For every natural number $h$,
write $H_h = \sum_{j=1}^{h} \frac{1}{j}$, $H^{(2)}_h = \sum_{j=1}^{h} \frac{1}{j^2}$ and
$O_n = \sum_{j=1}^{n} \frac{1}{2j - 1}$. Then
$$\sum_{n=0}^{\infty} \frac{\binom{2n}{n} O_n}{\binom{n+h}{h} \binom{2(n+h+1)}{n+h+1} (n + h + 1)^2}
= -\frac{(-1)^h \bigl(\frac{\pi^2}{6} - H^{(2)}_h\bigr)}{2 (h + 1) \binom{2(h+1)}{h+1}} +
\frac{(-1)^h (H_h + 2 \log 2) \, O_{h+1}}{(h + 1) \binom{2(h+1)}{h+1}} -
\sum_{n=0}^{h-1} \frac{(-1)^{h-n} \binom{h}{n} \, O_{h-n}}
{\binom{2(h-n)}{h-n} \binom{2(n+1)}{n+1} (n+1)^2}.$$

After replacing $n$ by $n - h$, the left side is
$\sum_{n \ge h} \binom{2(n-h)}{n-h} O_{n-h} /
\bigl(\binom{n}{h} \binom{2(n+1)}{n+1} (n + 1)^2\bigr)$.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 9, identity (22)
(`integers-2025-A18-thm-9`). -/
public theorem tsum_centralBinom_mul_odd_harmonic_div_choose_mul_centralBinom_mul_sq
    (h : ℕ) :
    ∑' n : ℕ, (n.centralBinom : ℝ) * (∑ j ∈ Finset.range n, 1 / (2 * (j : ℝ) + 1)) /
        (((n + h).choose h : ℝ) * ((n + h + 1).centralBinom : ℝ) * ((n : ℝ) + h + 1) ^ 2) =
      -((-1) ^ h * (Real.pi ^ 2 / 6 - ∑ j ∈ Finset.range h, 1 / ((j : ℝ) + 1) ^ 2) /
          (2 * ((h : ℝ) + 1) * ((h + 1).centralBinom : ℝ))) +
        (-1) ^ h * ((harmonic h : ℝ) + 2 * Real.log 2) /
            (((h : ℝ) + 1) * ((h + 1).centralBinom : ℝ)) *
          ∑ j ∈ Finset.range (h + 1), 1 / (2 * (j : ℝ) + 1) -
        ∑ n ∈ Finset.range h, (-1) ^ (h - n) * (h.choose n : ℝ) /
            (((h - n).centralBinom : ℝ) * ((n + 1).centralBinom : ℝ)) *
          (∑ j ∈ Finset.range (h - n), 1 / (2 * (j : ℝ) + 1)) / ((n : ℝ) + 1) ^ 2
    := by
  apply Complex.ofReal_injective
  push_cast
  exact shifted_series_complex h

end

end MetaMathlibExt
