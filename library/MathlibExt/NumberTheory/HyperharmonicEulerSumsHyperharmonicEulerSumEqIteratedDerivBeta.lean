/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import MathlibExt.NumberTheory.CatalanOddMultipleHarmonicDivTsum
public import MathlibExt.NumberTheory.CentralBinomialBetaPartialFractions
public import MathlibExt.NumberTheory.HyperharmonicEulerCentralBinomial
public import MathlibExt.NumberTheory.HyperharmonicEulerSums
public import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Beta-function evaluation of hyperharmonic Euler sums

This file proves `MetaMathlibExt.hyperharmonicEulerSum_eq_iteratedDeriv_beta`: for integers
$k, p \ge 0$ and complex numbers $r, a$ with $\operatorname{Re}(r) < p + 1$, $r$ not a positive
integer and $a$ not a nonpositive integer,
$p!\,k!\,S(k, r; p + 1; a) = (-1)^p D_a^p D_r^k B(a, 1 - r)$.

The Beta integral and the binomial series give
$B(b, 1 - s) = \sum_{n \ge 0} (s)_n / (n!\,(n + b))$ for $\operatorname{Re}(s) < 1$ and
$\operatorname{Re}(b) > 0$, where $(s)_n = s(s + 1) \cdots (s + n - 1)$. Telescoping extends
this to every $b$ that is not a nonpositive integer, and expanding in powers of $b - a$ gives
the $p$-th derivative in $b$. The recurrence $B(b, 1 - s) = (1 + b / (1 - s))\,B(b, 2 - s)$
extends the formula for the $p$-th derivative, strip by strip, to $\operatorname{Re}(s) < p + 1$.
Writing $B(b, 1 - s) = \Gamma(b)\,\Gamma(1 - s)\,(1/\Gamma)(b + 1 - s)$, the Leibniz rule shows
that the two orders of differentiation agree. Finally $(s)_n / n!$ is a polynomial in $s - r$
with coefficients $H_n^{[r]}(k)$, and a uniform bound on these coefficients gives the $k$-th
derivative in $s$ term by term. The hypothesis $\operatorname{Re}(a) > -k$ is not needed.

## References

* Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
  INTEGERS 26 (2026), Article A81, Theorem 1.
-/

namespace MetaMathlibExt

@[expose] public section

open Real

section Helpers

open Finset Filter MeasureTheory Polynomial
open scoped Topology

/-- The coefficient `(s)_n / n!` of the Beta series. -/
private noncomputable def coef (s : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ range n, (s + j)) / n.factorial

private lemma generalizedHyperharmonic_zero_eq_coef (n : ℕ) (s : ℂ) :
    generalizedHyperharmonic n 0 s = coef s n := by
  have h : (range n).powersetCard n = {range n} := by
    simpa using powersetCard_self (range n)
  simp [generalizedHyperharmonic, h, coef]

private lemma coef_mul_one_sub (s : ℂ) (n : ℕ) :
    coef s n * (1 - s) = coef (s - 1) n * (1 - s - n) := by
  have h : (∏ j ∈ range n, (s - 1 + j)) * (s - 1 + n) = (∏ j ∈ range n, (s + j)) * (s - 1) := by
    rw [← prod_range_succ (fun j : ℕ => s - 1 + (j : ℂ)) n, prod_range_succ']
    congr 1
    · exact prod_congr rfl fun j _ => by push_cast; ring
    · simp
  unfold coef
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  linear_combination h

private lemma coef_succ (s : ℂ) (n : ℕ) : coef s (n + 1) * (n + 1) = coef s n * (s + n) := by
  unfold coef
  rw [prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma choose_eq_coef (s : ℂ) (n : ℕ) : Ring.choose (s + n - 1) n = coef s n := by
  have hprod : (ascPochhammer ℂ n).eval s = ∏ j ∈ range n, (s + j) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
  rw [ascPochhammer_smeval_eq_eval, hprod, Ring.multichoose_eq, nsmul_eq_mul] at h
  unfold coef
  rw [← h]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).symm

private lemma exists_mul_le_norm (b : ℂ) (hb : ∀ m : ℕ, b ≠ -m) :
    ∃ c > 0, ∀ n : ℕ, c * (n + 1) ≤ ‖(n : ℂ) + b‖ := by
  have hfin : ∀ N : ℕ, ∃ c > 0, ∀ n < N, c * (n + 1) ≤ ‖(n : ℂ) + b‖ := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨c, hc, h⟩ := ih
      have hpos : 0 < ‖(N : ℂ) + b‖ :=
        norm_pos_iff.mpr fun h0 => hb N (by linear_combination h0)
      refine ⟨min c (‖(N : ℂ) + b‖ / (N + 1)), lt_min hc (by positivity), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h n hn)
      · calc
          _ ≤ ‖(n : ℂ) + b‖ / (n + 1) * (n + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c, hc, h⟩ := hfin (⌈2 * ‖b‖⌉₊ + 1)
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun n => ?_⟩
  by_cases hn : n < ⌈2 * ‖b‖⌉₊ + 1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (h n hn)
  · rw [not_lt] at hn
    have h1 : (⌈2 * ‖b‖⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have h2 : 2 * ‖b‖ ≤ ⌈2 * ‖b‖⌉₊ := Nat.le_ceil _
    have h3 : (n : ℝ) ≤ ‖(n : ℂ) + b‖ + ‖b‖ := by
      have := norm_add_le ((n : ℂ) + b) (-b)
      simpa using this
    calc
      _ ≤ 1 / 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by linarith

private lemma summable_coef (s : ℂ) (p : ℕ) (hs : s.re < p + 1) :
    Summable fun n : ℕ => ‖coef s n‖ / ((n : ℝ) + 1) ^ (p + 1) := by
  have h := (hyperharmonicEulerSum_duality 0 p s 0 hs (by simp)).1
  refine h.norm.congr fun n => ?_
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by norm_cast
  simp [generalizedHyperharmonic_zero_eq_coef, hn, ← zpow_natCast]

private lemma inv_Gamma_eq (z : ℂ) : (Complex.Gamma z)⁻¹ = z * (Complex.Gamma (z + 1))⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- The Beta series for `Re b > 0`. -/
private lemma hasSum_beta_of_re_pos (s b : ℂ) (hs : s.re < 1) (hb : 0 < b.re) :
    HasSum (fun n => coef s n / (n + b))
      (Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hb h1s
  have hne : Complex.Gamma (b + 1 - s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [hG, show b + (1 - s) = b + 1 - s by ring, mul_comm (Complex.Gamma _), mul_assoc,
    mul_inv_cancel₀ hne, mul_one]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one]
  let F : ℕ → ℝ → ℂ := fun n x => coef s n * (x : ℂ) ^ ((n : ℂ) + b - 1)
  have hre (n : ℕ) : -1 < ((n : ℂ) + b - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hint (n : ℕ) : Integrable (F n) (volume.restrict (Set.Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_cpow' (hre n)).const_mul _)
  have hval (n : ℕ) : ∫ x in Set.Ioc (0 : ℝ) 1, F n x = coef s n / (n + b) := by
    have hnb : (n : ℂ) + b ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_cpow (Or.inl (hre n))]
    simp [hnb, div_eq_mul_inv]
  have hnorm (n : ℕ) : ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ = ‖coef s n‖ / (n + b.re) := by
    have hpos : (0 : ℝ) < n + b.re := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x : ℝ => ‖coef s n‖ * x ^ (n + b.re - 1))
      fun x hx => by
        simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
        simp]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hpos.ne', div_eq_mul_inv]
  have hsum : Summable fun n => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ := by
    simp_rw [hnorm]
    have hm : 0 < min 1 b.re := lt_min one_pos hb
    refine ((summable_coef s 0 (by simpa using hs)).div_const (min 1 b.re)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_
    have hle : min 1 b.re * ((n : ℝ) + 1) ≤ n + b.re := by
      have := min_le_left 1 b.re
      have := min_le_right 1 b.re
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [pow_one, div_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hval] at key
  convert key using 1
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hball : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    have : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.mpr this
  have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    choose_eq_coef] at hbin
  have hF (n : ℕ) : F n x = coef s n * (x : ℂ) ^ n * (x : ℂ) ^ (b - 1) := by
    simp only [F]
    rw [show (n : ℂ) + b - 1 = (n : ℂ) + (b - 1) by ring, Complex.cpow_add _ _ hx0,
      Complex.cpow_natCast, mul_assoc]
  simp only [hF]
  rw [tsum_mul_right, hbin.tsum_eq, show (1 - s) - 1 = -s by ring, Complex.cpow_neg]
  ring

private lemma Phi_eq_shift (s b : ℂ) (hb : b ≠ 0) :
    Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹ =
      (b + 1 - s) / b *
        (Complex.Gamma (b + 1) * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 + 1 - s))⁻¹) := by
  rw [inv_Gamma_eq (b + 1 - s), Complex.Gamma_add_one b hb,
    show b + 1 - s + 1 = b + 1 + 1 - s by ring]
  field_simp

/-- One downward step of the Beta series in `b`, by telescoping. -/
private lemma hasSum_beta_step (s b : ℂ) (hs : s.re < 1) (hb : ∀ m : ℕ, b ≠ -m) {T : ℂ}
    (hT : HasSum (fun n => coef s n / (n + (b + 1))) T) :
    HasSum (fun n => coef s n / (n + b)) ((b + 1 - s) / b * T) := by
  obtain ⟨c, hc, hcb⟩ := exists_mul_le_norm b hb
  have hnb (n : ℕ) : (n : ℂ) + b ≠ 0 := fun h => hb n (by linear_combination h)
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hnb1 (n : ℕ) : (n : ℂ) + (b + 1) ≠ 0 := by
    have := hnb (n + 1)
    push_cast at this
    rwa [add_assoc, add_comm (1 : ℂ) b] at this
  have hS : Summable fun n => coef s n / (n + b) := by
    refine ((summable_coef s 0 (by simpa using hs)).div_const c).of_norm_bounded fun n => ?_
    rw [norm_div, pow_one, div_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith [hcb n])
  set S := ∑' n, coef s n / (n + b)
  let u : ℕ → ℂ := fun n => n * coef s n / (n + b)
  have hid (n : ℕ) : b * (coef s n / (n + b)) - (b + 1 - s) * (coef s n / (n + (b + 1))) =
      u (n + 1) - u n := by
    have h := coef_succ s n
    simp only [u]
    push_cast
    rw [show (n : ℂ) + 1 + b = n + (b + 1) by ring]
    field_simp [hnb n, hnb1 n]
    linear_combination (-((n : ℂ) + b)) * h
  have hdiff : HasSum (fun n => u (n + 1) - u n) (b * S - (b + 1 - s) * T) := by
    simpa only [hid] using (hS.hasSum.mul_left b).sub (hT.mul_left (b + 1 - s))
  have hlim : Tendsto u atTop (𝓝 (b * S - (b + 1 - s) * T)) := by
    have h := hdiff.tendsto_sum_nat
    simp only [sum_range_sub] at h
    simpa [u] using h
  have hL : b * S - (b + 1 - s) * T = 0 := by
    by_contra hne
    set L := b * S - (b + 1 - s) * T
    have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hne
    have hev : ∀ᶠ n in atTop, ‖L‖ / 2 < ‖u n‖ :=
      hlim.norm.eventually (Ioi_mem_nhds (half_lt_self hpos))
    have hsum : Summable fun n : ℕ => ‖L‖ / 2 * (n : ℝ)⁻¹ := by
      refine hS.norm.of_norm_bounded_eventually ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hu : ‖u n‖ = n * ‖coef s n / (n + b)‖ := by
        simp only [u, norm_div, norm_mul, Complex.norm_natCast]
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
        div_le_iff₀ hn0]
      linarith
    apply Real.not_summable_natCast_inv
    simpa [← mul_assoc, hpos.ne'] using hsum.mul_left (‖L‖ / 2)⁻¹
  have hSv : S = (b + 1 - s) / b * T := by
    field_simp
    linear_combination hL
  rw [← hSv]
  exact hS.hasSum

/-- The Beta series `B(b, 1 - s) = ∑ (s)_n / (n! (n + b))` for `Re s < 1` and `b ∉ -ℕ`. -/
private lemma hasSum_beta (s b : ℂ) (hs : s.re < 1) (hb : ∀ m : ℕ, b ≠ -m) :
    HasSum (fun n => coef s n / (n + b))
      (Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) := by
  have key : ∀ m : ℕ, ∀ b : ℂ, (∀ j : ℕ, b ≠ -j) → -(m : ℝ) < b.re →
      HasSum (fun n => coef s n / (n + b))
        (Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) := by
    intro m
    induction m with
    | zero =>
      intro b _ hb
      exact hasSum_beta_of_re_pos s b hs (by simpa using hb)
    | succ m ih =>
      intro b hb hre
      have hb1 : ∀ j : ℕ, b + 1 ≠ -j := fun j h => hb (j + 1) (by push_cast; linear_combination h)
      have h := ih (b + 1) hb1 (by simp; push_cast at hre; linarith)
      rw [Phi_eq_shift s b (by simpa using hb 0)]
      exact hasSum_beta_step s b hs hb h
  obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
  exact key m b hb (by linarith)

/-- If `f` is given near `z₀` by an absolutely convergent double series in powers of `z - z₀`,
its Taylor coefficients are the column sums. -/
private lemma hasSum_iteratedDeriv_of_double {f : ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → ℕ → ℂ) (hA : Summable fun x : ℕ × ℕ => ‖A x.1 x.2‖ * ρ ^ x.2)
    (hf : ∀ z, ‖z - z₀‖ < ρ → HasSum (fun n => ∑' q, A n q * (z - z₀) ^ q) (f z)) (q : ℕ) :
    HasSum (fun n => A n q) (iteratedDeriv q f z₀ / q.factorial) := by
  have hcol (q : ℕ) : Summable fun n => A n q := by
    have h : Summable fun n => ‖A n q‖ * ρ ^ q :=
      hA.comp_injective (i := fun n => (n, q)) fun n m h => by simpa using h
    exact Summable.of_norm ((h.div_const (ρ ^ q)).congr fun n => by
      field_simp)
  set C : ℕ → ℂ := fun q => ∑' n, A n q
  have key (w : ℂ) (hw : ‖w‖ < ρ) : HasSum (fun q => C q * w ^ q) (f (z₀ + w)) := by
    have hsum : Summable fun x : ℕ × ℕ => A x.1 x.2 * w ^ x.2 := by
      refine hA.of_norm_bounded fun x => ?_
      rw [norm_mul, norm_pow]
      gcongr
    have hrow (n : ℕ) : HasSum (fun q => A n q * w ^ q) (∑' q, A n q * w ^ q) :=
      (hsum.comp_injective (i := fun q => (n, q)) fun q q' h => by simpa using h).hasSum
    have h1 := hsum.hasSum.prod_fiberwise hrow
    have hfz := hf (z₀ + w) (by simpa using hw)
    simp only [add_sub_cancel_left] at hfz
    have htot := h1.unique hfz
    have hswap : HasSum (fun x : ℕ × ℕ => A x.2 x.1 * w ^ x.1) (f (z₀ + w)) := by
      have := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (htot ▸ hsum.hasSum)
      simpa [Function.comp_def] using this
    exact hswap.prod_fiberwise fun q => (hcol q).hasSum.mul_right (w ^ q)
  have hps : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ C) z₀ := by
    refine ⟨ENNReal.ofReal ρ, ?_, ENNReal.ofReal_pos.mpr hρ, fun {y} hy => ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' x : ℕ × ℕ, ‖A x.1 x.2‖ * ρ ^ x.2)
        fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hρ.le]
      calc
        ‖C n‖ * ρ ^ n ≤ (∑' m, ‖A m n‖) * ρ ^ n := by
          gcongr
          exact norm_tsum_le_tsum_norm (hcol n).norm
        _ = ∑' m, ‖A m n‖ * ρ ^ n := (tsum_mul_right).symm
        _ ≤ _ := by
          have hinj : Function.Injective fun m : ℕ => (m, n) := fun m m' h => by simpa using h
          exact Summable.tsum_le_tsum_of_inj _ hinj (fun x _ => by positivity) (fun m => le_rfl)
            (hA.comp_injective hinj) hA
    · have hy' : ‖y‖ < ρ := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff hρ).mp hy
      convert key y hy' using 1
      funext n
      simp [mul_comm]
  have heq := hps.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hps
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  rw [congrFun heq q]
  exact (hcol q).hasSum

private noncomputable abbrev Phi (b s : ℂ) : ℂ :=
  Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹

/-- Base case: the `p`-th derivative in `b` of the Beta function for `Re s < 1`. -/
private lemma hasSum_base (s a : ℂ) (hs : s.re < 1) (ha : ∀ m : ℕ, a ≠ -m) (p : ℕ) :
    HasSum (fun n => coef s n / (n + a) ^ (p + 1))
      ((-1) ^ p * iteratedDeriv p (fun b => Phi b s) a / p.factorial) := by
  obtain ⟨c, hc, hca⟩ := exists_mul_le_norm a ha
  have hna (n : ℕ) : (n : ℂ) + a ≠ 0 := fun h => ha n (by linear_combination h)
  set A : ℕ → ℕ → ℂ := fun n q => coef s n * (-1) ^ q / (n + a) ^ (q + 1)
  have hA : Summable fun x : ℕ × ℕ => ‖A x.1 x.2‖ * (c / 2) ^ x.2 := by
    have h1 := (summable_coef s 0 (by simpa using hs)).div_const c
    have h2 := summable_geometric_two
    refine (h1.mul_of_nonneg h2 (fun n => by positivity) fun n => by positivity).of_nonneg_of_le
      (fun x => by positivity) fun x => ?_
    obtain ⟨n, q⟩ := x
    have hn := hca n
    have hpos : 0 < c * (n + 1) := by positivity
    simp only [A, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, pow_one,
      zero_add]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hpos.trans_le hn) _)]
    calc
      ‖coef s n‖ * (c / 2) ^ q ≤ ‖coef s n‖ * ((c * (n + 1)) ^ q * (1 / 2) ^ q) := by
        gcongr
        rw [← mul_pow]
        gcongr
        nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      _ = ‖coef s n‖ / ((n : ℝ) + 1) / c * (1 / 2) ^ q * (c * (n + 1)) ^ (q + 1) := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  have hf (z : ℂ) (hz : ‖z - a‖ < c / 2) :
      HasSum (fun n => ∑' q, A n q * (z - a) ^ q) (Phi z s) := by
    have hzn (n : ℕ) : c / 2 * (n + 1) ≤ ‖(n : ℂ) + z‖ := by
      have h1 := norm_sub_norm_le ((n : ℂ) + a) (a - z)
      rw [show (n : ℂ) + a - (a - z) = n + z by ring, norm_sub_rev] at h1
      nlinarith [hca n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hz : ∀ m : ℕ, z ≠ -m := fun m h => by
      have := hzn m
      rw [h, add_neg_cancel, norm_zero] at this
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine (hasSum_beta s z hs hz).congr_fun fun n => ?_
    have hξ : ‖-(z - a) / (n + a)‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one (by simpa using hna n)]
      nlinarith [hca n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hterm (q : ℕ) : A n q * (z - a) ^ q = coef s n / (n + a) * (-(z - a) / (n + a)) ^ q := by
      simp only [A]
      rw [div_pow, neg_pow (z - a) q, pow_succ]
      field_simp
    simp only [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hξ]
    have hnz : (n : ℂ) + z ≠ 0 := fun h => hz n (by linear_combination h)
    have hna' : (n : ℂ) + a ≠ 0 := hna n
    have h1 : 1 - -(z - a) / (n + a) = (n + z) / (n + a) := by
      rw [eq_div_iff hna', sub_mul, div_mul_cancel₀ _ hna']
      ring
    rw [h1, inv_div]
    field_simp
  have h := (hasSum_iteratedDeriv_of_double (by positivity) A hA hf p).mul_left ((-1) ^ p)
  convert h using 1
  · funext n
    simp only [A]
    rw [mul_div_assoc', ← mul_assoc, mul_comm ((-1 : ℂ) ^ p) (coef s n), mul_assoc, ← mul_pow]
    norm_num
  · ring

private lemma analyticAt_inv_Gamma (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) z :=
  Complex.differentiable_one_div_Gamma.analyticAt z

private lemma analyticAt_Phi (s a : ℂ) (ha : ∀ m : ℕ, a ≠ -m) :
    AnalyticAt ℂ (fun b => Phi b s) a := by
  have hc : AnalyticAt ℂ (fun b : ℂ => b + 1 - s) a := by fun_prop
  exact ((Complex.analyticAt_Gamma a ha).mul analyticAt_const).mul
    ((analyticAt_inv_Gamma _).comp hc)

private lemma Phi_rec (s b : ℂ) (hs : s ≠ 1) :
    Phi b s = Phi b (s - 1) + (1 - s)⁻¹ * (b * Phi b (s - 1)) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [Phi]
  rw [show (1 : ℂ) - (s - 1) = (1 - s) + 1 by ring, show b + 1 - (s - 1) = (b + 1 - s) + 1 by ring,
    Complex.Gamma_add_one _ h1s, inv_Gamma_eq (b + 1 - s)]
  field_simp
  ring

private lemma iteratedDeriv_mul_id {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (q : ℕ) :
    iteratedDeriv (q + 1) (fun b => b * f b) a =
      a * iteratedDeriv (q + 1) f a + (q + 1) * iteratedDeriv q f a := by
  rw [iteratedDeriv_fun_mul contDiffAt_fun_id hf.contDiffAt, sum_range_succ', sum_range_succ']
  simp [iteratedDeriv_fun_id]
  ring

/-- The `p`-th derivative in `b` of the Beta function, for `Re s < m + 1 ≤ p + 1`. -/
private lemma hasSum_strip (m : ℕ) : ∀ s : ℂ, s.re < m + 1 → (∀ j : ℕ, s ≠ j + 1) →
    ∀ p : ℕ, m ≤ p → ∀ a : ℂ, (∀ j : ℕ, a ≠ -j) →
    HasSum (fun n => coef s n / (n + a) ^ (p + 1))
      ((-1) ^ p * iteratedDeriv p (fun b => Phi b s) a / p.factorial) := by
  induction m with
  | zero =>
    intro s hs _ p _ a ha
    exact hasSum_base s a (by simpa using hs) ha p
  | succ m ih =>
    intro s hs hs' p hp a ha
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hs1 : s ≠ 1 := by simpa using hs' 0
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hs1' : ∀ j : ℕ, s - 1 ≠ j + 1 := fun j h =>
      hs' (j + 1) (by push_cast; linear_combination h)
    have hre : (s - 1).re < m + 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      push_cast at hs
      linarith
    have X := ih (s - 1) hre hs1' (q + 1) (by omega) a ha
    have Y := ih (s - 1) hre hs1' q (by omega) a ha
    have han := analyticAt_Phi (s - 1) a ha
    have hfun : (fun b => Phi b s) = fun b => Phi b (s - 1) + (1 - s)⁻¹ * (b * Phi b (s - 1)) :=
      funext fun b => Phi_rec s b hs1
    have hD : iteratedDeriv (q + 1) (fun b => Phi b s) a =
        iteratedDeriv (q + 1) (fun b => Phi b (s - 1)) a + (1 - s)⁻¹ *
          (a * iteratedDeriv (q + 1) (fun b => Phi b (s - 1)) a +
            (q + 1) * iteratedDeriv q (fun b => Phi b (s - 1)) a) := by
      have hg : ContDiffAt ℂ (q + 1) (fun b : ℂ => (1 - s)⁻¹ * (b * Phi b (s - 1))) a :=
        (analyticAt_const.mul (analyticAt_id.mul han)).contDiffAt
      rw [hfun, iteratedDeriv_fun_add han.contDiffAt hg, iteratedDeriv_const_mul_field,
        iteratedDeriv_mul_id han q]
    rw [hD]
    set E1 := iteratedDeriv (q + 1) (fun b => Phi b (s - 1)) a
    set E0 := iteratedDeriv q (fun b => Phi b (s - 1)) a
    convert (X.mul_left ((1 - s)⁻¹ * (1 - s + a))).sub (Y.mul_left (1 - s)⁻¹) using 1
    · funext n
      have hna : (n : ℂ) + a ≠ 0 := fun h => ha n (by linear_combination h)
      have hc := coef_mul_one_sub s n
      rw [pow_succ _ (q + 1)]
      field_simp
      linear_combination hc
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring

private noncomputable abbrev invGamma (z : ℂ) : ℂ := (Complex.Gamma z)⁻¹

private lemma differentiable_iteratedDeriv_invGamma (m : ℕ) :
    Differentiable ℂ (iteratedDeriv m invGamma) := by
  induction m with
  | zero => simpa using Complex.differentiable_one_div_Gamma
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma analyticAt_iteratedDeriv_invGamma (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (iteratedDeriv m invGamma) z :=
  (differentiable_iteratedDeriv_invGamma m).analyticAt z

private lemma iteratedDeriv_iteratedDeriv_invGamma (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n invGamma) = iteratedDeriv (m + n) invGamma := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- The two orders of differentiation of the Beta function agree. -/
private lemma iteratedDeriv_swap (k p : ℕ) (r a : ℂ) (hr : ∀ m : ℕ, r ≠ m + 1)
    (ha : ∀ m : ℕ, a ≠ -m) :
    iteratedDeriv p (fun b => iteratedDeriv k (fun s => Phi b s) r) a =
      iteratedDeriv k (fun s => iteratedDeriv p (fun b => Phi b s) a) r := by
  have hGa := Complex.analyticAt_Gamma a ha
  have hγ : AnalyticAt ℂ (fun s : ℂ => Complex.Gamma (1 - s)) r := by
    have h1r : ∀ m : ℕ, 1 - r ≠ -m := fun m h => hr m (by linear_combination -h)
    exact (Complex.analyticAt_Gamma (1 - r) h1r).comp
      (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 1 - s) r)
  have hshift (m : ℕ) (c z : ℂ) : AnalyticAt ℂ (fun b => iteratedDeriv m invGamma (b + c)) z :=
    (analyticAt_iteratedDeriv_invGamma m _).comp (by fun_prop : AnalyticAt ℂ (fun b => b + c) z)
  have hsub (m : ℕ) (c z : ℂ) : AnalyticAt ℂ (fun s => iteratedDeriv m invGamma (c - s)) z :=
    (analyticAt_iteratedDeriv_invGamma m _).comp (by fun_prop : AnalyticAt ℂ (fun s => c - s) z)
  -- Leibniz in `b` for every fixed `s`.
  have hb (s : ℂ) : iteratedDeriv p (fun b => Phi b s) a = ∑ l ∈ range (p + 1),
      p.choose l * iteratedDeriv l Complex.Gamma a *
        (Complex.Gamma (1 - s) * iteratedDeriv (p - l) invGamma (a + 1 - s)) := by
    have hfun : (fun b => Phi b s) =
        fun b => Complex.Gamma b * (Complex.Gamma (1 - s) * invGamma (b + (1 - s))) := by
      funext b
      simp only [Phi, invGamma, add_sub_assoc, mul_assoc]
    have hg : ContDiffAt ℂ p
        (fun b => Complex.Gamma (1 - s) * invGamma (b + (1 - s))) a := by
      exact (analyticAt_const.mul ((analyticAt_inv_Gamma _).comp
        (by fun_prop : AnalyticAt ℂ (fun b : ℂ => b + (1 - s)) a))).contDiffAt
    rw [hfun, iteratedDeriv_fun_mul hGa.contDiffAt hg]
    refine sum_congr rfl fun l _ => ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const, add_sub_assoc]
  -- Leibniz in `s` for every fixed `b`.
  have hs (b : ℂ) : iteratedDeriv k (fun s => Phi b s) r = Complex.Gamma b *
      ∑ i ∈ range (k + 1), k.choose i * iteratedDeriv i (fun s => Complex.Gamma (1 - s)) r *
        ((-1) ^ (k - i) * iteratedDeriv (k - i) invGamma (b + (1 - r))) := by
    have hfun : (fun s => Phi b s) =
        fun s => Complex.Gamma b * (Complex.Gamma (1 - s) * invGamma (b + 1 - s)) := by
      funext s
      simp only [Phi, invGamma, mul_assoc]
    have hg : ContDiffAt ℂ k (fun s => invGamma (b + 1 - s)) r := by
      exact ((analyticAt_inv_Gamma _).comp
        (by fun_prop : AnalyticAt ℂ (fun s : ℂ => b + 1 - s) r)).contDiffAt
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hγ.contDiffAt hg]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_comp_const_sub (k - i) invGamma (b + 1)]
    beta_reduce
    rw [smul_eq_mul, add_sub_assoc]
  simp only [hs, hb]
  have hJt (i n : ℕ) : ContDiffAt ℂ n (fun b => (k.choose i : ℂ) *
      iteratedDeriv i (fun s => Complex.Gamma (1 - s)) r *
        ((-1) ^ (k - i) * iteratedDeriv (k - i) invGamma (b + (1 - r)))) a := by
    exact (analyticAt_const.mul (analyticAt_const.mul (hshift _ _ a))).contDiffAt
  have hJ : ContDiffAt ℂ p (fun b => ∑ i ∈ range (k + 1),
      k.choose i * iteratedDeriv i (fun s => Complex.Gamma (1 - s)) r *
        ((-1) ^ (k - i) * iteratedDeriv (k - i) invGamma (b + (1 - r)))) a :=
    ContDiffAt.sum fun i _ => hJt i p
  have hK (l : ℕ) : ContDiffAt ℂ k (fun s => (p.choose l : ℂ) * iteratedDeriv l Complex.Gamma a *
      (Complex.Gamma (1 - s) * iteratedDeriv (p - l) invGamma (a + 1 - s))) r := by
    exact (analyticAt_const.mul (hγ.mul (hsub _ _ r))).contDiffAt
  rw [iteratedDeriv_fun_mul hGa.contDiffAt hJ, iteratedDeriv_fun_sum fun l _ => hK l]
  refine sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hγ.contDiffAt (hsub _ _ r).contDiffAt,
    iteratedDeriv_fun_sum fun i _ => hJt i (p - l)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_add_const _ (iteratedDeriv (k - i) invGamma) (1 - r),
    iteratedDeriv_comp_const_sub (k - i) (iteratedDeriv (p - l) invGamma) (a + 1)]
  beta_reduce
  rw [smul_eq_mul, iteratedDeriv_iteratedDeriv_invGamma, iteratedDeriv_iteratedDeriv_invGamma,
    add_comm (p - l),
    add_sub_assoc]

private noncomputable def risingPoly (z : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ j ∈ range n, (X + C (z + j))

private lemma natDegree_risingPoly_le (z : ℂ) (n : ℕ) : (risingPoly z n).natDegree ≤ n :=
  calc
    _ ≤ ∑ j ∈ range n, (X + C (z + j)).natDegree := natDegree_prod_le _ _
    _ = n := by simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

private lemma generalizedHyperharmonic_eq_coeff (z : ℂ) (n k : ℕ) :
    generalizedHyperharmonic n k z = (risingPoly z n).coeff k / n.factorial := by
  unfold generalizedHyperharmonic
  split_ifs with h
  · rw [risingPoly, prod_X_add_C_coeff _ _ (by simpa using h), card_range]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_risingPoly_le z n).trans_lt
      (Nat.lt_of_not_le h)), zero_div]

private lemma norm_coeff_risingPoly_le (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε) (n k : ℕ) :
    ‖(risingPoly z n).coeff k‖ * ε ^ k ≤ ∏ j ∈ range n, (‖z + j‖ + ε) := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp [risingPoly, Polynomial.coeff_one]
  | succ n ih =>
    have h : risingPoly z (n + 1) = risingPoly z n * X + risingPoly z n * C (z + n) := by
      simp only [risingPoly, prod_range_succ, mul_add]
    rw [prod_range_succ, h]
    have hP := ih k
    rcases k with _ | k
    · rw [coeff_add, coeff_mul_X_zero, coeff_mul_C, zero_add, pow_zero, mul_one, norm_mul]
      rw [pow_zero, mul_one] at hP
      calc
        _ ≤ (∏ j ∈ range n, (‖z + j‖ + ε)) * ‖z + n‖ := by gcongr
        _ ≤ _ := by gcongr; linarith
    · rw [coeff_add, coeff_mul_X, coeff_mul_C]
      have hQ := ih k
      calc
        _ ≤ (‖(risingPoly z n).coeff k‖ + ‖(risingPoly z n).coeff (k + 1)‖ * ‖z + n‖) *
            ε ^ (k + 1) := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ = ‖(risingPoly z n).coeff k‖ * ε ^ k * ε +
            ‖(risingPoly z n).coeff (k + 1)‖ * ε ^ (k + 1) * ‖z + n‖ := by ring
        _ ≤ (∏ j ∈ range n, (‖z + j‖ + ε)) * ε + (∏ j ∈ range n, (‖z + j‖ + ε)) * ‖z + n‖ := by
          gcongr
        _ = _ := by ring

private lemma tsum_generalizedHyperharmonic_mul_pow (r x : ℂ) (n : ℕ) :
    ∑' k, generalizedHyperharmonic n k r * x ^ k = coef (r + x) n := by
  rw [tsum_eq_sum (s := range (n + 1)) fun k hk => by
    rw [generalizedHyperharmonic_of_lt (by simp at hk; omega), zero_mul]]
  simp only [generalizedHyperharmonic_eq_coeff, div_mul_eq_mul_div, ← sum_div]
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_risingPoly_le r n))]
  unfold coef risingPoly
  rw [eval_prod]
  congr 1
  exact prod_congr rfl fun j _ => by simp only [eval_add, eval_X, eval_C]; ring

/-- A uniform majorant for the Taylor coefficients of `(s)_n / n!` around `r`. -/
private lemma exists_majorant (r : ℂ) (p : ℕ) (hr : r.re < p + 1) :
    ∃ ε > 0, Summable fun n : ℕ =>
      (∏ j ∈ range n, (‖r + j‖ + ε)) / n.factorial / ((n : ℝ) + 1) ^ (p + 1) := by
  set ε : ℝ := ((p : ℝ) + 1 - r.re) / 3
  have hε : 0 < ε := by simp only [ε]; linarith
  set σ : ℝ := max (r.re + 2 * ε) (1 / 2)
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hσ : σ < p + 1 := max_lt (by simp only [ε]; linarith)
    (by have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
  have hsum := summable_coef (σ : ℂ) p (by simpa using hσ)
  obtain ⟨J, hJ⟩ := exists_nat_ge (r.im ^ 2 / ε - r.re)
  have hstep (j : ℕ) (hj : J ≤ j) : ‖r + j‖ + ε ≤ σ + j := by
    have h1 : r.im ^ 2 / ε ≤ r.re + j := by
      have : (J : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have h2 : r.im ^ 2 ≤ (r.re + j) * ε := (div_le_iff₀ hε).mp h1
    have h3 : 0 ≤ r.re + j := le_trans (by positivity) h1
    have hs := Complex.sq_norm_sub_sq_re (r + j)
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
      add_zero] at hs
    have h4 : ‖r + j‖ ≤ r.re + j + ε := by
      nlinarith [norm_nonneg (r + (j : ℂ)), sq_nonneg ε]
    have h5 : r.re + 2 * ε ≤ σ := le_max_left _ _
    linarith
  have hDpos (n : ℕ) : 0 < ∏ j ∈ range n, (σ + j) := prod_pos fun j _ => by positivity
  have hratio (n : ℕ) : ∏ j ∈ range (n + J), (‖r + j‖ + ε) ≤
      (∏ j ∈ range J, (‖r + j‖ + ε)) / (∏ j ∈ range J, (σ + j)) *
        ∏ j ∈ range (n + J), (σ + j) := by
    induction n with
    | zero => rw [zero_add, div_mul_cancel₀ _ (hDpos J).ne']
    | succ n ih =>
      rw [show n + 1 + J = n + J + 1 by omega, prod_range_succ, prod_range_succ, ← mul_assoc]
      exact mul_le_mul ih (hstep _ (by omega)) (by positivity)
        (mul_nonneg (div_nonneg (prod_nonneg fun j _ => by positivity) (hDpos J).le)
          (hDpos _).le)
  have hcoef (n : ℕ) : ‖coef (σ : ℂ) n‖ = (∏ j ∈ range n, (σ + j)) / n.factorial := by
    unfold coef
    rw [norm_div, norm_prod, Complex.norm_natCast]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨ε, hε, (summable_nat_add_iff J).mp ?_⟩
  refine (((summable_nat_add_iff J).mpr hsum).mul_left
    ((∏ j ∈ range J, (‖r + j‖ + ε)) / (∏ j ∈ range J, (σ + j)))).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  simp only [hcoef]
  calc
    _ ≤ (∏ j ∈ range J, (‖r + j‖ + ε)) / (∏ j ∈ range J, (σ + j)) *
        (∏ j ∈ range (n + J), (σ + j)) / (n + J).factorial / (((n + J : ℕ) : ℝ) + 1) ^ (p + 1) := by
      gcongr
      exact hratio n
    _ = _ := by ring

end Helpers


/-- **Beta-function evaluation of hyperharmonic Euler sums.** Let $k, p \ge 0$ be integers and
let $r, a$ be complex numbers with $\operatorname{Re}(r) < p + 1$ and $\operatorname{Re}(a) > -k$,
such that $r$ is not a positive integer and $a$ is not a nonpositive integer. Write
$H_n^{[r]}(k)$ for the generalized hyperharmonic number and let
$S(k, r; p + 1; a) = \sum_{n \ge k} H_n^{[r]}(k) / (n + a)^{p+1}$. Then

$$p! \, k! \, S(k, r; p + 1; a) = (-1)^p D_a^p D_r^k B(a, 1 - r),$$

where $B(a, 1 - r) = \Gamma(a) \Gamma(1 - r) \cdot (1/\Gamma)(a + 1 - r)$, with $1/\Gamma$ the
entire reciprocal of the Gamma function (zero at the poles of $\Gamma$), and $D_a^p D_r^k$ means
the $k$-th complex derivative in $r$ followed by the $p$-th complex derivative in $a$.

The source also states the identity at positive integers $r$, after removing the singularity of
$\Gamma(1 - r)$, and at nonpositive integers $a$, and extends it by analytic continuation; those
cases are not included here.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Theorem 1 (`integers-2026-A81-thm-1`). -/
public theorem hyperharmonicEulerSum_eq_iteratedDeriv_beta (k p : ℕ) (r a : ℂ)
    (hr : r.re < p + 1) (ha : -(k : ℝ) < a.re) (hr' : ∀ m : ℕ, r ≠ m + 1)
    (ha' : ∀ m : ℕ, a ≠ -m) :
    (p.factorial * k.factorial : ℂ) * hyperharmonicEulerSum k r (p + 1) a =
      (-1) ^ p * iteratedDeriv p (fun b => iteratedDeriv k
        (fun s => Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) r) a
    := by
  -- The bound `-k < Re a` is not needed: the proof works for every `a ∉ -ℕ`.
  have _ := ha
  have hswap : iteratedDeriv p (fun b => iteratedDeriv k
      (fun s => Complex.Gamma b * Complex.Gamma (1 - s) * (Complex.Gamma (b + 1 - s))⁻¹) r) a =
      iteratedDeriv k (fun s => iteratedDeriv p (fun b => Phi b s) a) r :=
    iteratedDeriv_swap k p r a hr' ha'
  rw [hswap]
  obtain ⟨ε, hε, hmaj⟩ := exists_majorant r p hr
  obtain ⟨c, hc, hca⟩ := exists_mul_le_norm a ha'
  obtain ⟨c', hc', hcr⟩ := exists_mul_le_norm (1 - r) fun m h => hr' m (by linear_combination -h)
  set ρ : ℝ := min (ε / 2) (min (c' / 2) (((p : ℝ) + 1 - r.re) / 2))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  set A : ℕ → ℕ → ℂ := fun n q => generalizedHyperharmonic n q r / ((n : ℂ) + a) ^ (p + 1)
  have hA : Summable fun x : ℕ × ℕ => ‖A x.1 x.2‖ * ρ ^ x.2 := by
    refine ((hmaj.div_const (c ^ (p + 1))).mul_of_nonneg summable_geometric_two
      (fun n => by positivity) fun n => by positivity).of_nonneg_of_le
        (fun x => by positivity) fun x => ?_
    obtain ⟨n, q⟩ := x
    simp only [A, norm_div, norm_pow]
    have h1 : ‖generalizedHyperharmonic n q r‖ * ε ^ q ≤
        (∏ j ∈ Finset.range n, (‖r + j‖ + ε)) / n.factorial := by
      rw [generalizedHyperharmonic_eq_coeff, norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
      gcongr
      exact norm_coeff_risingPoly_le r hε.le n q
    have h2 : ρ ^ q ≤ ε ^ q * (1 / 2) ^ q := by
      rw [← mul_pow]
      gcongr
      have := min_le_left (ε / 2) (min (c' / 2) (((p : ℝ) + 1 - r.re) / 2))
      linarith
    have h3 : (c * (n + 1)) ^ (p + 1) ≤ ‖(n : ℂ) + a‖ ^ (p + 1) := by
      gcongr
      exact hca n
    calc
      _ ≤ ‖generalizedHyperharmonic n q r‖ / ‖(n : ℂ) + a‖ ^ (p + 1) *
          (ε ^ q * (1 / 2) ^ q) := by gcongr
      _ = ‖generalizedHyperharmonic n q r‖ * ε ^ q / ‖(n : ℂ) + a‖ ^ (p + 1) * (1 / 2) ^ q := by
        ring
      _ ≤ (∏ j ∈ Finset.range n, (‖r + j‖ + ε)) / n.factorial / (c * (n + 1)) ^ (p + 1) *
          (1 / 2) ^ q := by gcongr
      _ = _ := by rw [mul_pow, mul_comm (c ^ (p + 1)), ← div_div]
  have hf (z : ℂ) (hz : ‖z - r‖ < ρ) : HasSum (fun n => ∑' q, A n q * (z - r) ^ q)
      ((-1) ^ p * iteratedDeriv p (fun b => Phi b z) a / p.factorial) := by
    have hzre : z.re < p + 1 := by
      have h1 := Complex.abs_re_le_norm (z - r)
      have h2 := (min_le_right _ _).trans (min_le_right _ _) |>.trans_lt' hz
      rw [Complex.sub_re] at h1
      linarith [(abs_le.mp h1).2]
    have hz' : ∀ j : ℕ, z ≠ j + 1 := by
      intro j hj
      have h1 := hcr j
      rw [show (j : ℂ) + (1 - r) = z - r by rw [hj]; ring] at h1
      have h2 : ρ ≤ c' / 2 := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (hasSum_strip p z hzre hz' p le_rfl a ha').congr_fun fun n => ?_
    simp only [A, div_mul_eq_mul_div]
    rw [tsum_div_const, tsum_generalizedHyperharmonic_mul_pow, add_sub_cancel]
  have hmain := hasSum_iteratedDeriv_of_double hρ A hA hf k
  have hconst : iteratedDeriv k
      (fun z => (-1) ^ p * iteratedDeriv p (fun b => Phi b z) a / p.factorial) r =
      (-1) ^ p / p.factorial *
        iteratedDeriv k (fun z => iteratedDeriv p (fun b => Phi b z) a) r := by
    rw [← iteratedDeriv_const_mul_field]
    congr 1
    funext z
    ring
  rw [hconst] at hmain
  have htsum : ∑' n : ℕ, generalizedHyperharmonic n k r / ((n : ℂ) + a) ^ ((p : ℤ) + 1) =
      ∑' n, A n k := by
    congr 1
  rw [hyperharmonicEulerSum_eq_tsum, htsum, hmain.tsum_eq]
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

end

end MetaMathlibExt
